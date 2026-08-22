#!/usr/bin/env python3
"""Summarise an IF_CUTSEL_STATS log produced by the instrumented ifMap.c.

One record per (mapping pass, AND node) whose best cut needs Boolean decomposition:

    pass,mode,sortmode,objid,nrefs,nleaves,delay,cost,area,ncuts,nseen,
    mincost_any,delay_mincost_any,mincost_nopenalty,nleaves_mincost_nopenalty

`cost` is the ACD LUT count of the cut the mapper KEPT.  `mincost_nopenalty` is the
cheapest ACD LUT count among every cut the mapper EVALUATED for that node whose delay
is no worse than the kept cut's -- i.e. a decomposition the mapper could have taken at
zero cost in delay.  `mincost_any` ignores the delay constraint.

The question the log answers: does the cut-selection cost model actually reward a
cheaper decomposition, or does it routinely discard one?

Usage:  cutsel_stats_report.py LOG [--pass N]
"""
from __future__ import annotations

import sys
from collections import defaultdict

COLS = ("pass mode sortmode objid nrefs nleaves delay cost area ncuts nseen "
        "mincost_any delay_mincost_any mincost_nopenalty nleaves_mincost_nopenalty "
        "nwide nwidefail nwidert nwideset mincost_wide maxcost_wide required").split()
FLOATCOLS = ("delay", "area", "delay_mincost_any", "required")
INF = 1 << 30


def load(path):
    rows = []
    with open(path) as fh:
        for line in fh:
            if not line.strip() or line.startswith("#"):
                continue
            parts = line.rstrip("\n").split(",")
            if len(parts) != len(COLS):
                continue
            r = {}
            for name, val in zip(COLS, parts):
                r[name] = float(val) if name in FLOATCOLS else int(val)
            rows.append(r)
    return rows


def summarise(rows, label):
    n = len(rows)
    if n == 0:
        print(f"  {label}: no records")
        return
    lost = [r for r in rows if r["mincost_nopenalty"] < r["cost"]]
    lost_any = [r for r in rows if r["mincost_any"] < r["cost"]]
    kept_sum = sum(r["cost"] for r in rows)
    free_sum = sum(min(r["cost"], r["mincost_nopenalty"]) for r in rows)
    any_sum = sum(min(r["cost"], r["mincost_any"]) for r in rows)
    excess = sum(r["cost"] - r["mincost_nopenalty"] for r in lost)
    print(f"  {label}")
    print(f"    nodes decomposed              {n}")
    print(f"    kept cut is cost-minimal      {100.0 * (n - len(lost)) / n:6.2f} %  "
          f"(among equally fast evaluated cuts)")
    print(f"    cheaper cut discarded         {100.0 * len(lost) / n:6.2f} %  "
          f"({len(lost)} nodes, {excess} LUTs of local excess)")
    print(f"    cheaper cut discarded (any)   {100.0 * len(lost_any) / n:6.2f} %")
    print(f"    sum kept cost                 {kept_sum}")
    print(f"    sum cost if cost-minimal      {free_sum}   ({100.0 * (kept_sum - free_sum) / kept_sum:.2f} % local excess)")
    print(f"    sum cost ignoring delay       {any_sum}")
    hist = defaultdict(int)
    for r in lost:
        hist[(r["cost"], r["mincost_nopenalty"])] += 1
    if hist:
        top = sorted(hist.items(), key=lambda kv: -kv[1])[:6]
        print("    kept->available (count):     " +
              "  ".join(f"{a}->{b}:{c}" for (a, b), c in top))


def main(argv):
    path = argv[1]
    rows = load(path)
    if not rows:
        print("empty log")
        return
    passes = sorted({r["pass"] for r in rows})
    print(f"log: {path}   records: {len(rows)}   passes: {passes}")
    for pid in passes:
        sub = [r for r in rows if r["pass"] == pid]
        mode = sub[0]["mode"]
        sort = sub[0]["sortmode"]
        summarise(sub, f"pass {pid} (Mode={mode}, SortMode={sort})")
    last = passes[-1]
    mapped = [r for r in rows if r["pass"] == last and r["nrefs"] > 0]
    print()
    summarise(mapped, f"FINAL PASS, nodes referenced in the mapping (pass {last})")
    print()
    summarise([r for r in mapped if r["nseen"] >= 2],
              f"FINAL PASS, mapped, >=2 candidate cuts survived the required-time filter")
    print()
    summarise([r for r in mapped if r["cost"] >= 2],
              f"FINAL PASS, mapped, kept cut actually needed decomposition (cost>=2)")
    print()
    summarise([r for r in rows if r["nseen"] >= 2 and r["cost"] >= 2],
              f"ALL PASSES, >=2 candidates and kept cost>=2")


if __name__ == "__main__":
    main(sys.argv)
