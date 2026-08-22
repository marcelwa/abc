#!/usr/bin/env python3
"""Eviction attribution report for the IF_EVICT_STATS CSV (agentic-synthesis, BACKLOG P1b).

The P1 supply measurement established that mapping pass 1 generates many Ashenhurst--Curtis
decomposable cuts per node and that on 14--66 % of those nodes not one survives the bounded
priority list.  It did not establish *what* discards them.  This report answers that from
the per-(pass, node) record ifMap.c writes, using the decisive comparison key computed by
the mapper's own comparator (If_ManSortCompareKeys), never a re-implementation.

Two references matter and they are not the same question:

  rank 0    the cut the mapper actually keeps.  Only ppCuts[0] is carried out of the pass,
            so losing to it is the loss with a consequence.
  marginal  the worst cut still in the list.  Losing to it is what "evicted from the
            priority list" means, and is the quantity the P1 headline counts.

Usage:  evict_report.py <csv> [<csv> ...]
"""
import sys
import csv
from collections import Counter

KEYS = {
    -1: "in-list/kept",
    0: "delay",
    1: "leafcount",
    2: "areaflow",
    3: "edge",
    4: "power",
    5: "useless",
    6: "tie",
}


def report(path):
    rows = []
    with open(path) as fh:
        rdr = csv.reader(r for r in fh if not r.startswith("#pass") or rows)
        # re-open properly: the header line starts with '#'
        pass
    with open(path) as fh:
        header = None
        for line in fh:
            line = line.strip()
            if not line:
                continue
            if line.startswith("#"):
                header = line[1:].split(",")
                continue
            if header is None:
                continue
            vals = line.split(",")
            if len(vals) != len(header):
                continue
            rows.append(dict(zip(header, vals)))

    if not rows:
        print(f"{path}: no records")
        return

    # pass 1 only: decomposable cuts are generated nowhere else
    p1 = [r for r in rows if int(r["pass"]) == 1]
    print(f"=== {path}")
    print(f"records total {len(rows)}, pass-1 records {len(p1)}")
    if not p1:
        return
    sortmode = Counter(r["sortmode"] for r in p1)
    print(f"pass-1 sort mode(s): {dict(sortmode)}   (0 = delay-first, 1 = area flow)")

    n = len(p1)
    kept_wide = sum(1 for r in p1 if r["keepwide"] == "1")
    none_survive = sum(1 for r in p1 if int(r["nwideset"]) == 0)
    print(f"nodes with >=1 feasible decomposable cut : {n}")
    print(f"  ... whose KEPT cut is a decomposition   : {kept_wide}  ({100.0*kept_wide/n:.1f} %)")
    print(f"  ... where none survives the list        : {none_survive}  ({100.0*none_survive/n:.1f} %)")

    for ref, col in (("rank 0 (the kept cut)", "key_rank0"), ("marginal survivor", "key_marg")):
        c = Counter(int(r[col]) for r in p1)
        lost = sum(v for k, v in c.items() if k >= 0)
        print(f"\n  decisive key of the BEST decomposable cut against the {ref}:")
        print(f"    loses at all: {lost}/{n} ({100.0*lost/n:.1f} %)")
        for k, v in sorted(c.items(), key=lambda kv: -kv[1]):
            if k < 0:
                continue
            print(f"      {KEYS[k]:<12} {v:8d}  ({100.0*v/max(lost,1):.1f} % of losses, "
                  f"{100.0*v/n:.1f} % of nodes)")

    print("\n  counterfactual: would the best decomposable cut win under the rule ...")
    for label, c0, cm in (("noleaf ", "cf_noleaf_r0", "cf_noleaf_m"),
                          ("perlut ", "cf_perlut_r0", "cf_perlut_m"),
                          ("disc   ", "cf_disc_r0", "cf_disc_m")):
        a = sum(1 for r in p1 if r[c0] == "1")
        b = sum(1 for r in p1 if r[cm] == "1")
        print(f"    {label} -> becomes rank 0 on {a:7d} ({100.0*a/n:5.1f} %) nodes; "
              f"enters the list on {b:7d} ({100.0*b/n:5.1f} %)")

    # the area-flow margin: how much of a discount would be needed
    ratios = sorted(float(r["arearatio_r0"]) for r in p1
                    if r["keepwide"] == "0" and float(r["arearatio_r0"]) > 0)
    if ratios:
        print("\n  area-flow ratio (best decomposable cut / kept cut), nodes whose kept cut "
              "is NOT a decomposition:")
        print(f"    n = {len(ratios)}")
        for tau in (0.01, 0.02, 0.05, 0.10, 0.20, 0.50):
            k = sum(1 for x in ratios if x <= 1.0 + tau)
            print(f"      ratio <= 1+{tau:<5} : {k:8d}  ({100.0*k/len(ratios):5.1f} %)")
        for q in (0.1, 0.25, 0.5, 0.75, 0.9):
            print(f"      quantile {q:<5}      : {ratios[int(q*(len(ratios)-1))]:.4f}")

    # pre-sort losses, so that "the sort did it" is not asserted by omission
    tot_fail = sum(int(r["nwidefail"]) for r in p1)
    tot_filt = sum(int(r["nwidefilt"]) for r in p1)
    tot_rt = sum(int(r["nwidert"]) for r in p1)
    tot_bad = sum(int(r["nwidebad"]) for r in p1)
    tot_wide = sum(int(r["nwide"]) for r in p1)
    print(f"\n  wide cuts in pass 1: {tot_wide} feasible, {tot_fail} rejected by ACD, "
          f"{tot_filt} dropped by the dominance filter, {tot_rt} by required time, "
          f"{tot_bad} with no delay")
    print()


if __name__ == "__main__":
    for a in sys.argv[1:]:
        report(a)
