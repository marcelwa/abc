#!/usr/bin/env python3
"""Eviction attribution for the IF_EVICT_STATS CSV (agentic-synthesis, BACKLOG P1b(a)).

Claim A3 of the decomposition-mapping paper says the eviction of decomposable cuts inside
mapping pass 1 is caused by the ranking key -- specifically that the leaf-count key is
sharing-blind and width is exactly what makes a cut decomposable.  Until this report existed
that was read off `ifCut.c`, not measured.  This script turns it into a distribution.

ABC's priority list is a lexicographic order on per-cut keys whose ORDER depends on the
pass's sort mode:

    sort mode 0 (delay round):  arrival, leaf count, area flow, edge, power
    sort mode 1 (area round) :  area flow, edge, power, leaf count

so "which key evicts" is not a property of the mapper, it is a property of the schedule.
Both are reported.

ACD cost is not a separate key in ABC: it enters through If_CutLutArea as the LUT-count term
of the area flow, A(c) = gamma(c) + sum of leaf flows.  So a loss on the area-flow key is
split further, using the mapper's own comparator, into

    ACD cost decisive       the cut wins once its decomposition is priced at one LUT
    support decisive        it loses even then -- its wider leaf set costs more area flow

which gives the four-way attribution (arrival / leaf count / ACD cost / area flow proper).

Two reference cuts are distinguished and conflating them is an error:

  rank 0    the cut the mapper keeps.  Only ppCuts[0] leaves the pass, so losing to it is
            the loss with a consequence.
  marginal  the worst cut still in the list.  Losing to it is what "evicted from the
            priority list" means, and is the quantity the P1 headline counts.

Usage:  evict_report.py <csv> [<csv> ...]
"""
import sys
from collections import Counter

KEYS = {
    -1: "in-list/kept",
    0: "arrival",
    1: "leafcount",
    2: "areaflow",
    3: "edge",
    4: "power",
    5: "useless",
    6: "tie",
}


def read(path):
    rows, header = [], None
    with open(path) as fh:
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
    return rows


def report(path):
    rows = read(path)
    if not rows:
        print(f"{path}: no records")
        return
    p1 = [r for r in rows if int(r["pass"]) == 1]
    print(f"=== {path}")
    print(f"records total {len(rows)}, pass-1 records {len(p1)}")
    if not p1:
        return
    sm = Counter(r["sortmode"] for r in p1)
    print(f"pass-1 sort mode(s): {dict(sm)}   "
          "(0 = delay round: arrival,leafcount,areaflow ; 1 = area round: areaflow,...,leafcount)")

    n = len(p1)
    kept_wide = sum(1 for r in p1 if r["keepwide"] == "1")
    none_survive = sum(1 for r in p1 if int(r["nwideset"]) == 0)
    print(f"nodes with >=1 feasible decomposable cut : {n}")
    print(f"  ... whose KEPT cut is a decomposition   : {kept_wide}  ({100.0*kept_wide/n:.1f} %)")
    print(f"  ... where none survives the list        : {none_survive}  ({100.0*none_survive/n:.1f} %)")

    has_nocost = "cf_nocost_r0" in p1[0]

    for ref, col, cfcol in (("rank 0 (the cut the mapper keeps)", "key_rank0", "cf_nocost_r0"),
                            ("the marginal survivor", "key_marg", "cf_nocost_m")):
        losers = [r for r in p1 if int(r[col]) >= 0]
        lost = len(losers)
        print(f"\n  FOUR-WAY ATTRIBUTION -- best decomposable cut vs {ref}")
        print(f"    loses at all: {lost}/{n} ({100.0*lost/n:.1f} %)")
        c = Counter(int(r[col]) for r in losers)
        for k, v in sorted(c.items(), key=lambda kv: -kv[1]):
            if k != 2 or not has_nocost:
                print(f"      {KEYS[k]:<22} {v:8d}  ({100.0*v/max(lost,1):5.1f} % of losses)")
                continue
            # split the area-flow losses into ACD cost vs. wider support
            af = [r for r in losers if int(r[col]) == 2]
            cost_dec = sum(1 for r in af if r[cfcol] == "1")
            supp_dec = len(af) - cost_dec
            print(f"      areaflow               {v:8d}  ({100.0*v/max(lost,1):5.1f} % of losses), of which")
            print(f"        ACD LUT cost         {cost_dec:8d}  ({100.0*cost_dec/max(lost,1):5.1f} % of losses)"
                  f"  -- wins once priced at one LUT")
            print(f"        wider support        {supp_dec:8d}  ({100.0*supp_dec/max(lost,1):5.1f} % of losses)"
                  f"  -- loses even then")

    print("\n  counterfactual: would the best decomposable cut win under the rule ...")
    cfs = [("noleaf ", "cf_noleaf_r0", "cf_noleaf_m"),
           ("perlut ", "cf_perlut_r0", "cf_perlut_m"),
           ("disc   ", "cf_disc_r0", "cf_disc_m")]
    if has_nocost:
        cfs.append(("nocost ", "cf_nocost_r0", "cf_nocost_m"))
    for label, c0, cm in cfs:
        a = sum(1 for r in p1 if r[c0] == "1")
        b = sum(1 for r in p1 if r[cm] == "1")
        print(f"    {label} -> becomes rank 0 on {a:7d} ({100.0*a/n:5.1f} %) nodes; "
              f"enters the list on {b:7d} ({100.0*b/n:5.1f} %)")

    ratios = sorted(float(r["arearatio_r0"]) for r in p1
                    if r["keepwide"] == "0" and float(r["arearatio_r0"]) > 0)
    if ratios:
        print("\n  area-flow ratio (best decomposable cut / kept cut), kept cut NOT a decomposition:")
        print(f"    n = {len(ratios)}")
        for tau in (0.01, 0.05, 0.20, 0.50):
            k = sum(1 for x in ratios if x <= 1.0 + tau)
            print(f"      ratio <= 1+{tau:<5} : {k:8d}  ({100.0*k/len(ratios):5.1f} %)")
        for q in (0.25, 0.5, 0.75):
            print(f"      quantile {q:<5}      : {ratios[int(q*(len(ratios)-1))]:.4f}")

    tot = {k: sum(int(r[k]) for r in p1)
           for k in ("nwide", "nwidefail", "nwidefilt", "nwidert", "nwidebad")}
    print(f"\n  wide cuts in pass 1: {tot['nwide']} feasible, {tot['nwidefail']} rejected by ACD, "
          f"{tot['nwidefilt']} dropped by the dominance filter, {tot['nwidert']} by required "
          f"time, {tot['nwidebad']} with no delay")
    print()


if __name__ == "__main__":
    for a in sys.argv[1:]:
        report(a)
