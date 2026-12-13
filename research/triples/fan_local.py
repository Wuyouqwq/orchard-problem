"""Check a rational price on one star or two ends of an edge. See fan-stars.md.

All rows are affine in p. The saved columns cover p=11,12,18,24.
The optional proposer uses SciPy. Verification uses only Python integers.
"""

from collections import Counter, defaultdict
from itertools import product, combinations_with_replacement
from pathlib import Path
import csv
import argparse

PRICES = (11, 12, 18, 24)
DEN = 120
TABLE = Path(__file__).with_name("fan_local.csv")


def require(ok, *detail):
    if not ok:
        raise ValueError(detail)


def dihedral(w):
    return all(w <= x[i:] + x[:i] for x in (w, w[::-1]) for i in range(len(w)))


def canonical(w, f):
    l = len(w)
    pairs = (w, f)
    return all(
        pairs
        <= (
            tuple(w[(i + j * k) % l] for k in range(l)),
            tuple(f[(i + (j - 1) // 2 + j * k) % l] for k in range(l)),
        )
        for i in range(l)
        for j in (-1, 1)
        if w[i] == w[0]
    )


def stars(X):
    # f[i] is failure between neighbor i and i+1.
    # X rays see no G, even through a triangle.
    n = 4 if X else 6
    for w in product("RXH" if X else "GRXH", repeat=n):
        if not dihedral(w):
            continue
        if "G" in w and any(
            w[i] == "G" and (w[i - 1] in "XH" or w[(i + 1) % n] in "XH")
            for i in range(n)
        ):
            continue
        for f in product(
            *[((0,) if "G" in a + b else (0, 1)) for a, b in zip(w, w[1:] + w[:1])]
        ):
            if not canonical(w, f):
                continue
            if not X and not sum(f) and all(a in "RG" for a in w):
                continue
            if X and any(
                a == "X" and not f[i - 1] and not f[i] for i, a in enumerate(w)
            ):
                continue
            yield w, f


def gstars():
    for w in product("GR", repeat=6):
        if "R" not in w or not dihedral(w):
            continue
        v = Counter()
        live = "GGG" in "".join(w + w)

        def stat(i, d):
            return 0 if w[(i + d) % 6] == "R" else 1 if w[(i + 2 * d) % 6] == "G" else 2

        def add(k, j):
            if w.count("R") == 3 and "GGG" in "".join(w + w):
                v["g13"] += 1
            else:
                v[
                    pair(
                        *[
                            4 if not live and h == 1 else 5 if live and h == 1 else h
                            for h in (k, j)
                        ]
                    )
                ] += 1

        for i, a in enumerate(w):
            if a == "R" and w[i - 1] == w[(i + 1) % 6] == "G":
                m = "m" + "".join(sorted((str(stat(i, 1)), str(stat(i, -1)))))
                v[
                    "m44"
                    if m == "m11" and not live
                    else "m24"
                    if m == "m12" and not live
                    else m
                ] += 1
            if a == "R" and w[(i + 1) % 6] == "R":
                add(stat(i, -1), stat(i + 1, 1))
        s = "".join(w)
        maximal = max(map(len, (s + s).split("R")))
        yield "G " + s, v, (0, 1, 2 * (maximal - 4)) if maximal >= 3 else (6, 0, 0)


def rx(pair):
    return "e" + "-".join(sorted(pair))


def xstars():
    for w, f in stars(True):
        opts = []
        for i in range(4):
            opts.append(
                (0, 1, 2) if w[i] == w[(i + 1) % 4] == "R" and not f[i] else (0,)
            )
        for out in product(*opts):
            if (
                not sum(f)
                and "H" not in w
                and (1 not in out[::2] or 1 not in out[1::2])
            ):
                continue
            v = Counter(E=sum(f), X=1, A=w.count("H"))
            v["xb"] = sum(
                f[i - 1]
                and not f[i]
                and f[(i + 1) % 4]
                and w[i] == w[(i + 1) % 4] == "R"
                for i in range(4)
            )
            for i, a in enumerate(w):

                def side(d):
                    k = (i + (d - 1) // 2) % 4
                    b = w[(i + d) % 4]
                    if f[k]:
                        return "Q"
                    if b == "R":
                        return "R" + str(out[k])
                    return b

                if a == "R":
                    key = rx([side(1), side(-1)])
                    v[key] += 1
                    if key == "eQ-R0" and sum(f) > 1 or key == "eR0-R1" and sum(f) > 0:
                        v["cold"] -= 1
                if a == "X":
                    if sum(f) == 1 and "H" not in w:
                        v["owe"] += 1
                    if sum(f) >= 2:
                        v["owe"] -= 1
            yield "X " + "".join(w) + " " + digits(f) + " " + digits(out), v, (0, 0, 0)


def digits(it):
    return "".join(map(str, it))


def rstars(half):
    # A single or double flag at two consecutive G letters.
    # Additional tags describe the lengths of the adjacent runs at the G vertex.
    for w, f in stars(False):
        n = 6
        corners = sum(f)
        for flags in product(
            *[((1, 2) if a + b == "GG" else (0,)) for a, b in zip(w, w[1:] + w[:1])]
        ):
            zeros = [
                i
                for i, a in enumerate(w)
                if a == "G" and not flags[i] and not flags[i - 1]
            ]
            ones = [
                i for i, a in enumerate(w) if a == "G" and 1 in (flags[i], flags[i - 1])
            ]
            options = product(
                *(
                    ["03"] * len(zeros)
                    + [
                        ("145" if not flags[i] or not flags[i - 1] else "14")
                        for i in ones
                    ]
                )
            )
            for types in options:
                iv = dict(zip(zeros + ones, types))
                yield from rstar(half, w, f, flags, iv, corners, n)


def rstar(half, w, f, flags, iv, corners, n):
    v = Counter(E=corners, A=w.count("H"))
    if "".join(w) == "GRXRXR" and corners == 1 and (f[2] or f[3]) and iv.get(0) == "3":
        v["cold"] += 1
    for i in range(n):
        if (
            iv.get(i) == "3"
            and not f[i - 2]
            and not f[(i + 1) % n]
            and sorted((w[i - 2], w[(i + 2) % n])) == ["R", "X"]
        ):
            v["heat"] += 1
    for i, a in enumerate(w):

        def side(d):
            k = (i + (d - 1) // 2) % n
            j = (i + d) % n
            b = w[j]
            if f[k]:
                if a == "R" and w[(i - d) % n] == "G":
                    return "Q" + str(f[(k + 2 * d) % n])
                return "Q"
            if a == "X" and b == "R":
                return "R" + str(
                    1 if f[(k + d) % n] else 0 if w[(j + d) % n] == "G" else 2
                )
            if b == "G":
                return "G" + iv.get(j, str(flags[(k + d) % n]))
            if b == "X" and a == "R":
                return "X" + str(f[(k + d) % n])
            return b

        if a == "G" and flags[i - 1] and flags[i]:
            m = "m" + digits(sorted([flags[i - 1], flags[i]]))
            v[
                "m44"
                if m == "m11" and iv[i] == "4"
                else "m24"
                if m == "m12" and iv[i] == "4"
                else m
            ] -= 1
        elif a == "X":
            v[rx([side(1), side(-1)])] -= 1
        elif a == "R":
            sides = tuple(sorted((side(-1), side(1))))
            if sides[0].startswith("G"):
                tag = tuple(s[:1] for s in sides)
                if sides[0] == "G1" and (
                    sides[1] == "X1"
                    or sides[1] == "R"
                    and (f[(i + 2) % n] if w[(i + 1) % n] == "R" else f[(i - 3) % n])
                ):
                    v["heat"] -= 1
                if sides[0] == "G1" and sides[1] == "X0" and (corners or "H" in w):
                    v["cold"] -= 1
                typ = (sides, min(1, corners))
                half[tag].add(typ)
                v["a" + "".join(sides) + str(typ[1])] += 1
    save = 0
    for i in range(n):
        if flags[i] == 1 and ((iv[i] == "4") != (iv[(i + 1) % 6] == "4")):
            j = i if iv[i] != "4" else (i + 1) % 6
            save += 2 if iv[j] == "5" or flags[j - 1] == flags[j] == 1 else 1
    cost = (6, 0, -save)
    yield (
        "R "
        + "".join(w)
        + " "
        + digits(f)
        + " "
        + digits(flags)
        + " "
        + "".join(iv.get(i, "-") for i in range(n)),
        v,
        cost,
    )


def pair(x, y):
    return "g" + digits(sorted((x, y)))


def valid(x, y):
    return pair(x, y) in ("g13", "g55", "g22", "g00", "g02", "g04", "g24")


def links(half):
    # Match the two views of a regular D edge. If both apices are G,
    # their two possible matchings are retained.
    for tag in sorted(half):
        for (a, f), (b, h) in combinations_with_replacement(sorted(half[tag]), 2):
            v = Counter()
            k = "a" + "".join(a) + str(f)
            l = "a" + "".join(b) + str(h)
            v[k] -= 1
            v[l] -= 1
            if tag == ("G", "G"):
                for s, t in ((a, b), (a, b[::-1])):
                    z = v.copy()
                    if any(not valid(s[i][1], t[i][1]) for i in range(2)):
                        continue
                    for i in (0, 1):
                        z[pair(s[i][1], t[i][1])] -= 1
                    yield k + " " + l + " " + str(t), z, (0, 0, 0)
            else:
                first = digits(sorted((a[0][1], b[0][1])))
                if not valid(a[0][1], b[0][1]):
                    continue
                if tag[1] == "X" and a[1] == b[1] == "X1":
                    v["xb"] -= 1
                if first == "55" and tag[1] == "X" and min(f, h) == 0:
                    continue
                if first == "55" and tag[1] == "Q" and a[1] == b[1] == "Q0":
                    continue
                v["g" + first] -= 1
                yield k + " " + l, v, (0, 0, 0)


def get_rows():
    half = defaultdict(set)
    yield from gstars()
    yield from xstars()
    yield from rstars(half)
    yield from links(half)


def value(cost, p):
    c, q, s = cost
    return (c + p * q) * DEN + s * (p - 6) * (DEN // 4)


def propose():
    import os

    for var in (
        "OPENBLAS_NUM_THREADS",
        "MKL_NUM_THREADS",
        "NUMEXPR_NUM_THREADS",
        "OMP_NUM_THREADS",
    ):
        os.environ[var] = "1"
    import numpy as np
    from scipy.sparse import csc_matrix
    from scipy.optimize import linprog

    rows = {
        (tuple(sorted((k, a) for k, a in v.items() if a)), c): name
        for name, v, c in get_rows()
    }
    keys = sorted({k for v, c in rows for k, a in v})
    ix = {k: i for i, k in enumerate(keys)}
    i, j, r = zip(*[(i, ix[k], a) for i, (v, c) in enumerate(rows) for k, a in v])
    mat = csc_matrix((r, (i, j)), shape=(len(rows), len(keys)))
    bounds = [
        (0, None)
        if k in ("E", "A", "cold", "heat", "owe")
        else (None, 0)
        if k == "xb"
        else (None, None)
        for k in keys
    ]
    results = []
    for p in PRICES:
        b = np.array([value(c, p) for v, c in rows])
        res = linprog(
            [117 if k == "X" else 456 if k == "E" else 0 for k in keys],
            -mat,
            -b,
            bounds=bounds,
            method="highs",
        )
        require(res.success, p)
        x = np.rint(res.x).astype(int)
        if p == 24:
            x[ix["X"]] = -75 * DEN // 2
        require((mat @ x >= b).all(), p, "rounding", np.min(mat @ x - b))
        results.append(x)
    with TABLE.open("w", newline="", encoding="ascii") as target:
        wr = csv.writer(target, lineterminator="\n")
        wr.writerow(["key", *PRICES])
        wr.writerows(zip(keys, *results))


def read():
    with TABLE.open(encoding="ascii") as source:
        rows = csv.reader(source)
        require(next(rows) == ["key", *map(str, PRICES)])
        prices = {}
        for key, *v in rows:
            require(len(v) == len(PRICES) and key not in prices)
            prices[key] = list(map(int, v))
    return prices


def allowance(p):
    # Return four times the three rates on X, a failed corner, and a high ray.
    return (
        30 - 7 * p if p <= 12 else 54 - 9 * p if p <= 18 else 18 - 7 * p,
        48 + 4 * p if p <= 12 else 12 + 7 * p,
        10 * p + 12,
    )


def audit():
    prices = read()
    count = Counter()
    for name, row, cost in get_rows():
        count[name[0]] += 1
        for j, p in enumerate(PRICES):
            require(
                sum(a * prices[k][j] for k, a in row.items()) >= value(cost, p),
                name,
                p,
                row,
            )
    for j, p in enumerate(PRICES):
        require(
            all(prices[k][j] >= 0 for k in ("A", "E", "owe", "cold", "heat"))
            and prices["xb"][j] <= 0
        )
        for k, a in zip(("X", "E", "A"), allowance(p)):
            require(4 * prices[k][j] == a * DEN, k, p, a, prices[k][j])
    print(
        "PASS fan local",
        dict(count),
        "prices",
        PRICES,
        "integer comparisons",
        sum(count.values()) * len(PRICES),
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--propose", action="store_true")
    if cli.parse_args().propose:
        propose()
    audit()
