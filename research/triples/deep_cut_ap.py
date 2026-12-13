"""Maximal arithmetic progressions on a large integral cubic.

All rows are conditional on a violation, the smooth group law and the
per-exterior-point grid bound in deep_cut_ap.md.  Only integer arithmetic
is used.  Use --emit to rebuild the CSV or no arguments to check it.
"""

from collections import Counter
import csv
from functools import cache
import os
from pathlib import Path
import sys

for key in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ[key] = "1"

import numpy as np  # noqa: E402  Limit numerical worker pools before import.

TABLE = Path(__file__).with_suffix(".csv")
HEADER = ("n", "m", "aaa_max")
# Upper endpoints of the table domain, exclusive. No larger-m theorem is
# used in checking the table entries.
STOPS = (
    75,
    77,
    76,
    79,
    78,
    80,
    79,
    82,
    81,
    83,
    82,
    85,
    84,
    86,
    85,
    88,
    87,
    89,
    88,
    91,
    90,
    92,
    91,
    93,
)


def domain():
    for n, stop in enumerate(STOPS, 96):
        for m in range(67, stop):
            yield n, m


def bounds():
    """The default outside the CSV domain is the trivial cap m."""
    with TABLE.open(encoding="ascii", newline="") as f:
        reader = csv.reader(f)
        if tuple(next(reader)) != HEADER:
            raise ValueError("bad header")
        rows = [tuple(map(int, row)) for row in reader]
    if [(n, m) for n, m, _ in rows] != list(domain()):
        raise ValueError("bad domain")
    return {(n, m): cap for n, m, cap in rows}


def defect_budget(n):
    return n - 4 - 2 * (n % 3 == 0)


def order_bound(n, m, s):
    """Lower bound on a finite order, using both t=5 and t=6."""
    k = n - m
    f = defect_budget(n)
    ans = []
    for y in range(m - s + 1):
        if y * (m - 2 * y - k) > f:
            continue
        u = m - y
        heavy = (n - u) * (2 * u - n + 1) - f
        # Some exterior point has at least this many unoriented marks.
        marks = (heavy + 2 * k - 1) // (2 * k)
        ans.append(max(u, 10 * marks - 90, 12 * marks - 156))
    return min(ans)


@cache
def incidence(s):
    """Partner counts at a literal sum. Each unordered triple contributes 6."""
    out = []
    totals = []
    for t in range(3 * s - 2):
        row = []
        for i in range(s):
            v = t - i
            ways = max(0, s - abs(v - (s - 1)))
            ways -= int(0 <= v <= 2 * s - 2 and v % 2 == 0)
            ways -= 2 * int(0 <= t - 2 * i < s)
            ways += 2 * int(t == 3 * i)
            row.append(ways)
        out.append(row)
        totals.append(sum(row))
    return out, totals


def shapes(n, s, qmin, stats):
    """All sums after reversal, finite orders and one infinite tail per sum."""
    end = 3 * (s - 1)
    rows, total = incidence(s)
    e = int(n % 2 == 0)
    budget = 2 * defect_budget(n) - e * (n - s)
    thresh = s * (s - 1 - (n - s)) - budget
    # Also excludes the case with no collinear triple in the progression.
    if not (thresh > 0 and qmin > s):
        raise ValueError(n, s, qmin)
    for sigma in range(end // 2 + 1):
        for q in range(max(qmin, sigma + 1), end - sigma + 1):
            stats["multiple orders"] += 1
            targets = range(sigma, end + 1, q)
            if sum(total[t] for t in targets) < thresh:
                continue
            p = [s - 1 - sum(rows[t][i] for t in targets) for i in range(s)]
            if sum(max(e, v - (n - s)) for v in p) <= budget:
                yield sigma, q, q, p
        if total[sigma] < thresh:
            continue
        p = [s - 1 - v for v in rows[sigma]]
        if sum(max(e, v - (n - s)) for v in p) > budget:
            continue
        # A single target implies q>end-sigma>=sigma.
        start = max(qmin, end + 1 - sigma)
        for q in range(start, 2 * s - 1):
            yield sigma, q, q, p
        yield sigma, 0, max(start, 2 * s - 1), p


def top(values, h):
    """Sum the h largest entries on each last axis."""
    if not h:
        return 0
    return np.partition(values, -h, axis=-1)[..., -h:].sum(axis=-1)


def candidates(s, r, sigma, q):
    """AP pair completions, grouped by side, then r anonymous candidates."""
    last = s - 1
    pool = {}
    for t in range(2 * last + 1):
        w = (sigma - t) % q if q else sigma - t
        if 0 <= w <= s or w == (-1 % q if q else -1):
            continue
        pool.setdefault(w, []).append(t)

    def left(w):
        return 2 * w > last + q if q else w < 0

    vertices = sorted(pool, key=lambda w: not left(w))
    nl = sum(map(left, vertices))
    weights = np.zeros((len(vertices) + r, s), dtype=np.int64)
    for i, w in enumerate(vertices):
        for t in pool[w]:
            weights[i, max(0, t - last) : min(t, last) + 1] = 1
            if t % 2 == 0:
                weights[i, t // 2] = 0
    return vertices, nl, weights


def edges(s, r, sigma, q, q0, vertices):
    """Entries completing into the segment receive their J-dependent cost later."""
    last = s - 1
    nv = len(vertices)
    w = np.array(vertices, dtype=np.int64)
    z = sigma - w[:, None] - w
    if q:
        z %= q
        rank = np.zeros(q, dtype=np.int64)
        for i in vertices:
            rank[i] = q * min(i - last, q - i) + i
        mx = np.maximum(rank[w][:, None], rank[w])
        pay = (rank[z] > 0) & (rank[z] < mx)
        uncertain = False
    else:
        dist = np.maximum(-w, w - last)
        mx = np.maximum(dist[:, None], dist)
        pay = (np.maximum(-z, z - last) <= mx) | (z + q0 <= last + mx) | (z - q0 >= -mx)
        uncertain = ((z < 0) & (z + q0 < s)) | (z >= q0)
    ii, jj = np.where((z >= 0) & (z < s))
    edge = np.full((nv + r, nv + r), 6, dtype=np.int64)
    edge[:nv, :nv] = np.where(uncertain, 6, 3 * pay)
    return edge, ii, jj, z[ii, jj]


def certificate(n, m, s, sigma, q, q0, p, stats):
    k = n - m
    r = m - s
    f = defect_budget(n)
    e = int(n % 2 == 0)
    vertices, nl, weights = candidates(s, r, sigma, q)
    cuts = (slice(0, nl), slice(nl, len(weights)))
    coeff = np.asarray(p, dtype=np.int64)
    diff = coeff - (n - s) + 2 * r - e
    shift = np.where(np.arange(s) <= sigma - s, 1, -1)
    edge = None
    for left in range(min(nl, r) + 1):
        need = (left, r - left)
        # A choice of test rows. Its optimality is immaterial.
        active = coeff > k + e + (r - 2 * left) * shift
        target = s * e + diff @ active + r * (m - 1 - k) - (2 * f - k * e)
        reward = weights @ (1 + 2 * active)
        naive = sum(top(reward[sl], h) for sl, h in zip(cuts, need))
        if naive + 3 * r * (r - 1) < target:
            continue
        if r <= 1:
            return False
        stats["edge tests"] += 1
        if edge is None:
            edge, ii, jj, cc = edges(s, r, sigma, q, q0, vertices)
        edge[ii, jj] = 4 + 2 * active[cc]
        tab = reward + (r - 1) * edge
        np.fill_diagonal(tab, -1000000)
        scores = (r - 1) * reward
        for c in (0, 1):
            sl = cuts[c]
            h = need[c]
            if h:
                scores[sl] += top(tab[sl, sl], h - 1)
                scores[cuts[1 - c]] += top(tab[cuts[1 - c], sl], h)
        maximum = sum(top(scores[sl], h) for sl, h in zip(cuts, need))
        if maximum >= 2 * (r - 1) * target:
            return False
    return True


def excluded(n, m, s, stats):
    qmin = order_bound(n, m, s)
    if qmin <= s:
        return False
    for sigma, q, q0, p in shapes(n, s, qmin, stats):
        stats["graph tests"] += 1
        if not certificate(n, m, s, sigma, q, q0, p, stats):
            return False
    stats["excluded lengths"] += 1
    return True


def floor_cap(n):
    return max(56, (n + 6) // 2) - 1


def propose(n, m):
    stats = Counter()
    for s in range(m, floor_cap(n), -1):
        if not excluded(n, m, s, stats):
            return s
    return floor_cap(n)


def emit():
    rows = [(n, m, propose(n, m)) for n, m in domain()]
    with TABLE.open("w", encoding="ascii", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(HEADER)
        writer.writerows(rows)


def verify():
    counts = Counter()
    for (n, m), cap in bounds().items():
        if not floor_cap(n) <= cap <= m:
            raise ValueError("invalid cap", n, m, cap)
        counts["rows"] += 1
        counts["improved rows"] += int(cap < m)
        for s in range(cap + 1, m + 1):
            if not excluded(n, m, s, counts):
                raise ValueError("unproved length", n, m, s)
    return counts


if __name__ == "__main__":
    if sys.argv[1:] == ["--emit"]:
        emit()
    elif sys.argv[1:]:
        raise SystemExit("usage: deep_cut_ap.py [--emit]")
    else:
        print(verify())
