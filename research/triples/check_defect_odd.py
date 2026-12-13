"""Exact checks of the odd-order circulation/winding and deletion laws.

The 19-point configuration is the explicit algebraic realization recorded
in docs/derivations.tex, not an output of a search. All signs are exact.
"""
from __future__ import annotations

from functools import lru_cache
from itertools import combinations, permutations, product

from check_defect import (
    Edge, Sign, affine, changed_chart, check, cubic, parity, require, sgn,
)


def seed19() -> Sign:
    # Arithmetic in Z[y]/(y^3 - 3*y^2 - 18*y + 27).
    def mul(a, b):
        v = [0]*5
        for i in range(3):
            for j in range(3):
                v[i+j] += a[i]*b[j]
        for i in (4, 3):
            v[i-1] += 3*v[i]
            v[i-2] += 18*v[i]
            v[i-3] -= 27*v[i]
        return tuple(v[:3])

    def add(a, b, m=1):
        return tuple(x + m*z for x, z in zip(a, b))

    # The polynomial decreases strictly on [1,2], with opposite end signs.
    # L/d and (L+1)/d enclose the real root throughout.
    low, d = 1, 1
    for _ in range(96):
        d *= 2
        h = 2*low+1
        v = h**3 - 3*h*h*d - 18*h*d*d + 27*d**3
        require(v, "unexpected rational root")
        low = h if v > 0 else h-1

    def sign(a):
        u, v, w = a
        if a == (0, 0, 0):
            return 0
        lo = u*d*d + v*d*(low+(v < 0)) + w*(low+(w < 0))**2
        hi = u*d*d + v*d*(low+(v > 0)) + w*(low+(w > 0))**2
        require(0 < lo or hi < 0, "unresolved field sign", a)
        return 1 if lo > 0 else -1

    def rotate(p):
        return (p[2], p[0], p[1])

    def swap(p):
        return (p[0], p[2], p[1])

    # P1 is multiplied by 3 and P2 by 6.
    x, y = (18, 0, -1), (0, 3, 0)
    u, z, neg = (1, 0, 0), (0, 0, 0), (-1, 0, 0)
    p1 = (x, y, add((9, 0, 0), add(x, y), -1))
    p2 = tuple(add((9, 0, 0), v, -1) for v in swap(p1))
    six = [(z, u, neg), p1, p2, (z, z, u), rotate(swap(p2)), rotate(swap(p1))]
    pts = six + list(map(rotate, six)) + [rotate(rotate(p)) for p in six] + [(u, u, u)]
    lifts = [sign(add(add(a, b, 2), c, 4)) for a, b, c in pts]
    require(all(lifts), "height zero")
    table = {}
    for i, j, k in combinations(range(19), 3):
        det = z
        for a, b, c in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
            minor = add(mul(pts[j][b], pts[k][c]), mul(pts[j][c], pts[k][b]), -1)
            det = add(det, mul(pts[i][a], minor))
        val = sign(det) * lifts[i] * lifts[j] * lifts[k]
        for a, b, c in permutations((i, j, k)):
            table[a, b, c] = val*sgn((b-a)*(c-a)*(c-b))
    triples = {p for p, v in table.items() if v == 0 and p[0] < p[1] < p[2]}
    expected = {p for p in combinations(range(18), 3) if sum(p) % 18 == 0}
    expected.update(tuple(sorted((i, -2*i % 18, 18))) for i in (1, 5, 7, 11, 13, 17))
    require(triples == expected and len(triples) == 52, "19-point incidences")
    return lambda a, b, c: table.get((a, b, c), 0)


def odd_lines(n: int, det: Sign):
    vs = range(n)
    used = set()
    lines = []
    arcs = []
    for a, b in combinations(vs, 2):
        if (a, b) in used:
            continue
        line = [j for j in vs if not det(a, b, j)]
        used.update(combinations(line, 2))
        p = next(j for j in vs if det(a, b, j))
        row = tuple(line)
        line.sort(key=lambda i: sum(det(p, j, i) > 0 for j in row))
        lines.append(line)
        if len(line) % 2 == 0:
            # Orient consecutive pairs by the sign of the other points.
            for i, j in zip(line[::2], line[1::2]):
                w = parity(sum(det(i, j, v) < 0 for v in vs))
                arcs.append(Edge(i, j, w))
    return lines, arcs


def winding(det: Sign, arcs: list[Edge], p: int, r: int) -> int:
    count = 0
    for e in arcs:
        a = det(p, r, e.a)
        b = det(p, r, e.b)
        side = det(e.a, e.b, p)
        require(side, "winding at a vertex on an even line")
        if a <= 0 < b and side > 0:
            count += e.weight
        if b <= 0 < a and side < 0:
            count -= e.weight
    return count


def rich(m: int) -> int:
    if m < 4:
        return 0
    k = (m+1)//2
    return k*(k-1)//2


def odd_check(n: int, orient: Sign):
    det = lru_cache(None)(orient)
    lines, arcs = odd_lines(n, det)
    t = sum(len(l) == 3 for l in lines)
    loss = sum(rich(len(l)) for l in lines)
    degree = [0]*n
    net = [0]*n
    for e in arcs:
        net[e.a] += e.weight
        net[e.b] -= e.weight
        degree[e.a] += 1
        degree[e.b] += 1
    require(not any(net), "circulation", net)
    data = {}
    for p in range(n):
        if degree[p] == 0:
            m = sum(line.index(p) % 2 for line in lines if p in line)
            w = winding(det, arcs, p, (p+1) % n)
            require(w == winding(det, arcs, p, (p-1) % n), "ray", p)
            require(w == parity(m)*(m//2), "index", p, m, w)
            data[p] = (m, w)
        if n < 4:
            continue
        rest = [i for i in range(n) if i != p]
        tt, _, _, q, xm, xp = check(n-1, lambda i, j, k: det(rest[i], rest[j], rest[k]))
        correction = sum(len(l)-1 for l in lines if p in l and len(l) % 2 == 0)
        require(tt == t - sum(len(l) == 3 for l in lines if p in l)
                + sum(len(l) == 4 for l in lines if p in l), "deletion", p)
        require(8*(xm-xp) - (q-n+1) ==
                8*(t + loss) - (n*n-1) + 4*correction, "odd crossing", p)
    return t, data


def main():
    seed = seed19()
    tests = [(n, cubic(n)) for n in (5, 7, 9, 15, 17, 19, 21, 23, 27)]
    tests += [(19, seed),
              (9, affine(list(product(range(3), repeat=2)))),
              (25, affine(list(product(range(5), repeat=2)))),
              (15, affine(list(product(range(5), range(3)))))]
    count = 0
    for n, ori in tests:
        for f in (ori, changed_chart(n, ori, 0, 1), changed_chart(n, ori, 1, n//2)):
            t, data = odd_check(n, f)
            if ori is seed:
                require(t == 52 and len(data) == 6, "seed", t, data)
                print("19 / 52 (middle, winding)", data)
            count += n
    print("PASS", 3*len(tests), "odd charts,", count, "one-point deletions")


if __name__ == "__main__":
    main()
