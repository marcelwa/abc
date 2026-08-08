#!/usr/bin/env python3
"""Summarise an ACD_STATS log produced by the instrumented ac_decomposition.hpp.

The log has one record per (ACD call, free-set size explored):

    nvars,late,use_first,ok,best_fs,best_mu,num_luts,fs,min_mu,thr,exact

`min_mu` is the smallest column multiplicity seen over all free sets of size
`fs`; `thr` is the feasibility threshold 2^(k-fs); `exact` is 0 when the
enumeration bailed out early so `min_mu` is an upper bound on the true minimum.

Two questions this answers:

  A. How often does ACD fail, and when it fails, how far above threshold is the
     best multiplicity?  A failure with min_mu == thr+1 is one an ISF collapse
     could plausibly rescue; min_mu == 4*thr is not.
  B. When ACD succeeds, is the multiplicity sitting just above a LUT-count
     boundary?  num_luts is 2/3/4/5 for mu in {2}/{3,4}/{5..8}/{9..16}, so a
     success at mu in {3,5,9} costs one LUT more than a success one lower.
"""

from __future__ import annotations

import collections
import sys


def luts_for(mu: int) -> int:
    if mu <= 2:
        return 2
    if mu <= 4:
        return 3
    if mu <= 8:
        return 4
    return 5


def main(path: str) -> None:
    calls: dict[tuple, dict] = {}
    rows = []
    with open(path) as fh:
        for line in fh:
            if line.startswith("#") or not line.strip():
                continue
            f = line.rstrip().split(",")
            if len(f) != 11:
                continue
            rows.append(tuple(int(x) for x in f))

    # A "call" is a maximal run of rows sharing the same header fields; rows for
    # one call are emitted consecutively, so group by position.
    call_list = []
    cur = None
    for r in rows:
        head = r[:7]
        if cur is None or cur["head"] != head:
            cur = {"head": head, "fs": []}
            call_list.append(cur)
        cur["fs"].append(r[7:])

    n = len(call_list)
    if n == 0:
        print("no records")
        return

    ok = [c for c in call_list if c["head"][3] == 1]
    bad = [c for c in call_list if c["head"][3] == 0]
    rej = [c for c in call_list if c["head"][3] < 0]
    print(f"ACD calls           : {n}")
    print(f"  succeeded         : {len(ok)} ({100.0*len(ok)/n:.2f}%)")
    print(f"  searched, failed  : {len(bad)} ({100.0*len(bad)/n:.2f}%)")
    print(f"  rejected up front : {len(rej)} ({100.0*len(rej)/n:.2f}%)")
    if rej:
        why = collections.Counter((-c["head"][3], c["head"][1]) for c in rej)
        names = {1: "support > 11 vars", 2: "late > max_free_set_vars", 3: "late > k-1"}
        for (r, late), cnt in sorted(why.items()):
            print(f"    reason={names.get(r, r):26s} late={late:<2d} {cnt:>8d}")

    print("\n-- successes: multiplicity and LUT cost --")
    mu_hist = collections.Counter(c["head"][5] for c in ok)
    total_luts = sum(c["head"][6] for c in ok)
    for mu in sorted(mu_hist):
        share = 100.0 * mu_hist[mu] / max(1, len(ok))
        print(f"  mu={mu:<3d} luts={luts_for(mu)}  {mu_hist[mu]:>8d}  ({share:5.2f}%)")
    if ok:
        print(f"  LUTs/decomposition : {total_luts/len(ok):.3f}")

    # How many successes sit exactly one above a LUT-count boundary?
    boundary = sum(mu_hist.get(m, 0) for m in (3, 5, 9))
    if ok:
        print(
            f"  at a boundary (mu in 3,5,9): {boundary} "
            f"({100.0*boundary/len(ok):.2f}%) -- each is one LUT saved if mu drops by 1"
        )
        best = total_luts - boundary
        print(f"  LUTs/decomposition if every boundary case collapsed by 1: {best/len(ok):.3f}")

    print("\n-- failures: distance from threshold, by free-set size --")
    for fs in range(1, 8):
        gaps = collections.Counter()
        for c in bad:
            for row in c["fs"]:
                if row[0] != fs:
                    continue
                mu, thr, exact = row[1], row[2], row[3]
                if mu == 0xFFFFFFFF or thr == 0:
                    continue
                gaps[(mu - thr, exact)] += 1
        if not gaps:
            continue
        tot = sum(gaps.values())
        print(f"  |FS|={fs}  (n={tot})")
        for (gap, exact), cnt in sorted(gaps.items())[:8]:
            tag = "exact" if exact else "lower-bd"
            print(f"    mu-thr = {gap:<4d} [{tag:8s}] {cnt:>8d}  ({100.0*cnt/tot:5.2f}%)")

    print("\n-- support size of the decomposed cut --")
    nv = collections.Counter((c["head"][0], c["head"][3]) for c in call_list)
    for (v, okf) in sorted(nv):
        print(f"  nvars={v:<3d} ok={okf}  {nv[(v, okf)]}")


if __name__ == "__main__":
    main(sys.argv[1])
