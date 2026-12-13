"""Independent standard-library check for deep_cut_ap.csv.

Build the progression incidence counts by enumerating triples. Group
admissible orders by their sets of actual possible sums. Give each
candidate an explicit weighted list of progression partners and sort
the available neighbors in Python integers.
"""

import csv
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path

FILE = Path(__file__).with_name("deep_cut_ap.csv")


@cache
def segment(s):
    rows = [[0] * s for _ in range(3 * s - 2)]
    pairs = [[] for _ in range(2 * s - 1)]
    for a, b in combinations(range(s), 2):
        pairs[a + b].extend([a, b])
    for a, b, c in combinations(range(s), 3):
        for i in (a, b, c):
            rows[a + b + c][i] += 2
    return pairs, rows, [sum(row) for row in rows]


def min_order(n, m, s, f):
    for h in range(s, 5 * n + 1):
        marks = min((h + 90) // 10, (h + 156) // 12)
        for u in range(s, min(h, m) + 1):
            if (m - u) * (2 * u - n) > f:
                continue
            if (n - u) * (2 * u - n + 1) <= f + 2 * (n - m) * marks:
                return h
    raise ValueError((n, m, s))


def necessary(n, m, s, f, e, first):
    if first <= s or s * (2 * s - n - 1) + e * (n - s) <= 2 * f:
        raise ValueError(n, m, s, first)
    _, rows, totals = segment(s)
    length = len(rows)
    bound = s * (2 * s - n - 1) + e * (n - s) - 2 * f
    for sig in range((length + 1) // 2):
        tail = max(first, 2 * s - 1, length - sig)
        if sig >= tail:
            raise ValueError(sig, tail)
        for modulus in range(max(first, sig + 1), tail + 1):
            sums = range(sig, length, modulus)
            if sum(totals[i] for i in sums) < bound:
                continue
            losses = [s - 1 - sum(rows[t][i] for t in sums) for i in range(s)]
            if sum(max(e, loss + s - n) for loss in losses) + e * (n - s) > 2 * f:
                continue
            yield sig, modulus, modulus == tail, losses


def graph(s, sig, h, tail, r):
    pairs = segment(s)[0]
    # Enumerate all pair sums including positions with no distinct pairs.
    pay = {}
    for t, indices in enumerate(pairs):
        w = sig - t
        if not tail:
            w %= h
        if -1 <= w <= s or (not tail and w == h - 1):
            continue
        pay.setdefault(w, []).extend(indices)
    right = []
    left = []
    for v in pay:
        isleft = (v < 0) if tail else (h - v < v - s + 1)
        (left if isleft else right).append(v)
    for i in range(1, r + 1):
        anon = 20 * h + i
        pay[anon] = []
        right.append(anon)
    return pay, [left, right]


def edge(s, sig, h, tail, items, w, v):
    """Negative values stand for a progression index awaiting its row price."""
    if w > 10 * h or v > 10 * h:
        return 6
    z = sig - w - v
    if not tail:
        z %= h
        if z < s:
            return -z - 1
        if z not in items:
            return 0

        def order(x):
            return min(h - x, x - s + 1), x

        return 3 if order(w) > order(z) or order(v) > order(z) else 0
    if 0 <= z < s:
        return -z - 1
    if z <= s - 1 - h or z >= h:
        return 6
    for x in (w, v):
        d = max(-x, x - s + 1)
        if -d <= z <= s - 1 + d or z <= s - 1 + d - h or z >= h - d:
            return 3
    return 0


def check_graph(n, m, s, f, e, sig, h, tail, losses, counts):
    r = m - s
    k = n - m
    pay, branches = graph(s, sig, h, tail, r)
    neighbors = {}
    for a in range(min(r, len(branches[0])) + 1):
        need = [a, r - a]
        active = {
            i
            for i, v in enumerate(losses)
            if v > k + e + (r - 2 * a if i + s <= sig else 2 * a - r)
        }
        threshold = (
            (n - r - len(active)) * e
            + r * (m - 1 - k)
            - 2 * f
            + sum(losses[i] + r - k for i in active)
        )
        value = {
            v: sum(1 + 2 * (i in active) for i in indices) for v, indices in pay.items()
        }

        def best(scores):
            return sum(
                sum(sorted((scores[x] for x in grp), reverse=True)[:size])
                for size, grp in zip(need, branches)
            )

        if best(value) + 6 * (r * (r - 1) // 2) < threshold:
            continue
        if r < 2:
            raise ValueError(n, m, s, sig, h, tail, a)
        counts["edge tests"] += 1
        if not neighbors:
            for w in pay:
                neighbors[w] = [
                    [(v, edge(s, sig, h, tail, pay, w, v)) for v in group if v != w]
                    for group in branches
                ]
        scores = {}
        for w in pay:
            scores[w] = (r - 1) * value[w]
            for index, options in enumerate(neighbors[w]):
                take = need[index] - int(w in branches[index])
                if take <= 0:
                    continue
                options_sorted = sorted(
                    (
                        value[v]
                        + (r - 1)
                        * (cost if cost >= 0 else 4 + 2 * (-1 - cost in active))
                        for v, cost in options
                    ),
                    reverse=True,
                )
                scores[w] += sum(options_sorted[:take])
        if best(scores) >= 2 * (r - 1) * threshold:
            raise ValueError(n, m, s, sig, h, tail, a)


def verify():
    counts = Counter()
    with FILE.open(encoding="ascii") as stream:
        for row in csv.DictReader(stream):
            n, m, cap = (int(row[k]) for k in ["n", "m", "aaa_max"])
            counts["rows"] += 1
            f = n - 6 if n % 3 == 0 else n - 4
            e = (n - 1) % 2
            for s in range(m, cap, -1):
                counts["lengths"] += 1
                first = min_order(n, m, s, f)
                for args in necessary(n, m, s, f, e, first):
                    counts["graph tests"] += 1
                    check_graph(n, m, s, f, e, *args, counts)
    return counts


if __name__ == "__main__":
    print(verify())
