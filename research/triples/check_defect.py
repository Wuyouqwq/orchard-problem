"""Exact geometric tests of the signed defect identities.

The inputs are fixed constructions, not a search.  The cubic family is
represented by signs of determinants, with no trigonometric approximation.
No third-party dependencies.  Run under ordinary Python 3.10+.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product
from typing import Callable


Sign = Callable[[int, int, int], int]


def sgn(x: int) -> int:
    return (x > 0) - (x < 0)


def parity(k: int) -> int:
    return 1 - 2 * (k % 2)


def require(cond: bool, *args) -> None:
    if not cond:
        raise ValueError(args)


def affine(xy: list[tuple[int, int]]) -> Sign:
    def orient(i: int, j: int, k: int) -> int:
        a, b = xy[i]
        c, d = xy[j]
        e, f = xy[k]
        return sgn((c - a) * (f - b) - (d - b) * (e - a))
    return orient


def cubic(n: int) -> Sign:
    # For theta_i = pi*i/n the determinant is
    # sin(i-j) sin(i-k) sin(j-k) sin(i+j+k) in units of pi/n.
    # All heights sin(theta_i) + epsilon*cos(theta_i) are positive
    # for sufficiently small positive epsilon.
    def orient(i: int, j: int, k: int) -> int:
        q, r = divmod(i + j + k, n)
        return sgn((i - j) * (i - k) * (j - k)) * parity(q) if r else 0
    return orient


def changed_chart(n: int, orient: Sign, a: int, b: int) -> Sign:
    # Height [a,b,p]+epsilon in normalized affine lifts.
    h = [orient(a, b, v) or 1 for v in range(n)]
    return lambda i, j, k: h[i] * h[j] * h[k] * orient(i, j, k)


@dataclass(frozen=True)
class Edge:
    a: int
    b: int
    weight: int


def arrangement(n: int, det: Sign) -> tuple[list[list[int]], list[Edge]]:
    vertices = range(n)
    used = set()
    lines = []
    edges = []
    for a, b in combinations(vertices, 2):
        if (a, b) in used:
            continue
        side = [det(a, b, v) for v in vertices]
        line = [v for v in vertices if side[v] == 0]
        used.update(combinations(line, 2))
        off = next((v for v in vertices if side[v]), None)
        require(off is not None, "collinear set")
        # Compare two sites on a line by viewing them from one fixed point.
        line.sort(key=lambda i, p=off, row=tuple(line):
                  sum(det(p, j, i) > 0 for j in row))
        require(all(det(off, i, j) > 0 for i, j in combinations(line, 2)),
                "bad ranks", line)
        lines.append(line)
        if len(line) % 2 == 0:
            weight = parity(side.count(1))
            require(weight == parity(side.count(-1)), "side parity")
            edges.extend(Edge(i, j, weight)
                         for i, j in zip(line[::2], line[1::2]))
    require(len(used) * 2 == n * (n - 1), "pair partition")
    return lines, edges


def crosses(det: Sign, e: Edge, f: Edge) -> bool:
    a, b, c, d = e.a, e.b, f.a, f.b
    return (det(a, b, c) * det(a, b, d) == -1
            and det(c, d, a) * det(c, d, b) == -1)


def components(n: int, edges: list[Edge]) -> list[set[int]]:
    adj = [set() for _ in range(n)]
    for e in edges:
        adj[e.a].add(e.b)
        adj[e.b].add(e.a)
    todo = set(range(n))
    groups = []
    while todo:
        group = set()
        stack = [min(todo)]
        while stack:
            i = stack.pop()
            if i not in group:
                group.add(i)
                stack.extend(adj[i] - group)
        groups.append(group)
        todo.difference_update(group)
    return groups


def local_check(n: int, lines: list[list[int]], edges: list[Edge],
                det: Sign) -> None:
    groups = components(n, edges)
    for part in groups + [set().union(*groups[::2])]:
        require(len(part) % 2 == 0, "component parity")
        inside = [e for e in edges if e.a in part]
        outside = [e for e in edges if e.a not in part]
        net = -sum(e.weight*f.weight for e in inside for f in outside
                   if crosses(det, e, f))
        cost = 0
        for line in lines:
            if len(line) % 2:
                d = sum(parity(i) for i, p in enumerate(line) if p in part)
                cost += d*(d-1)
        require(4*net == cost >= 0, "component", part, net, cost)
    # Nonconstant signed masks also test the bilinear version.
    x = [i % 3 - 1 for i in range(n)]
    y = [(i*i + 3*i + 2) % 7 - 3 for i in range(n)]

    def jump(e, f, z):
        return (z[f.a] * det(e.a, e.b, f.a)
                - z[f.b] * det(e.a, e.b, f.b))
    left = sum(e.weight * f.weight * jump(e, f, y) * jump(f, e, x)
               for e in edges for f in edges)
    right = 0
    for line in lines:
        if len(line) % 2:
            right += sum(x[i]*y[i] for i in line)
            right -= (sum(parity(k)*x[i] for k, i in enumerate(line))
                      * sum(parity(k)*y[i] for k, i in enumerate(line)))
    require(left == right, "weighted trace", left, right)


def check(n: int, orient: Sign) -> tuple:
    require(n % 2 == 0 and n >= 4, "even size")
    vs = range(n)
    tab = [[[orient(i, j, k) for k in vs] for j in vs] for i in vs]

    def det(i, j, k):
        return tab[i][j][k]

    lines, edges = arrangement(n, det)
    sizes = Counter(map(len, lines))
    m = len(edges)
    b = [0] * n
    deg = [0] * n
    row = [[0] * n for _ in vs]
    for e in edges:
        for i, j in ((e.a, e.b), (e.b, e.a)):
            b[i] += e.weight
            deg[i] += 1
            for k in vs:
                row[i][k] += e.weight * det(i, j, k)
    require(all(d % 2 for d in deg), "reduced degree", deg)
    for line in lines:
        for i, j in combinations(range(len(line)), 2):
            a, c = line[i], line[j]
            if len(line) % 2 == 0:
                require(row[a][c] == row[c][a] == 0, "even line", line)
            else:
                require(row[a][c] * row[c][a] == parity(j - i - 1),
                        "odd line", line, i, j, row[a][c], row[c][a])
    t = sum(len(line) // 2 for line in lines if len(line) % 2)
    plus = minus = 0
    for e, f in combinations(edges, 2):
        if crosses(det, e, f):
            if e.weight == f.weight:
                plus += 1
            else:
                minus += 1
    q = sum(v * v for v in b)
    require(8 * (minus - plus) == 2 * (t - m) + q,
            "crossings", n, minus, plus, t, m, q)
    # One displaced line on either side of each spanned line. This checks
    # real half-planes without constructing any allowable sequence.
    for line in lines:
        a, c = line[:2]
        for s in (-1, 1):
            left = [det(a, c, k) == s for k in vs]
            cut = sum(e.weight for e in edges if left[e.a] != left[e.b])
            require(cut == sum(left) % 2, "cut", line, s)
    local_check(n, lines, edges, det)
    return sizes[3], m, t, q, minus, plus


def main():
    samples = {
        "collinear triple": [(0, 0), (3, 0), (7, 0), (4, 1)],
        "quadrangle": [(0, 0), (1, 0), (1, 1), (0, 1)],
        "concurrent chords": [(i, i*i) for i in (-3, -2, -1, 2, 3, 6)],
        "four-rich": list(product(range(4), repeat=2)),
        "five-rich": list(product(range(5), range(4))),
        "six-rich": list(product(range(6), range(4))),
        "pencil": [(i, 0) for i in range(13)] + [(0, 1)],
    }
    count = 0
    for name, xy in samples.items():
        n = len(xy)
        orient = affine(xy)
        out = check(n, orient)
        check(n, changed_chart(n, orient, 0, n - 1))
        count += 2
        print(name, "(T, m, odd, sumsq, X-, X+)", out)
    for n in (4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 30, 42, 64):
        ori = cubic(n)
        for o in (ori, changed_chart(n, ori, 1, n // 2),
                  changed_chart(n, ori, 1, n - 2)):
            out = check(n, o)
            count += 1
            require(out[0] == n*(n-3)//6 + 1, "cubic", n)
        print("cubic", n, "last chart", out)
    print("PASS", count, "fixed charts")


if __name__ == "__main__":
    main()
