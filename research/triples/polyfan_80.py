"""Refinements of polyfan_close.py. See polyfan_80.md.

The verification uses the standard library. SciPy is optional.
"""

import argparse
import csv
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, lcm
from pathlib import Path

import polyfan_close as close
from fan_local import require, rx
from polyfan_close import cost16, nonnegative

# Four times the price, X, E. At all prices A = 3 + 5p/2.
RATES = (
    (28, "-9/4", "67/4"),
    (43, "-81/16", "283/16"),
    (44, "-37/8", "141/8"),
    (45, "-69/16", "141/8"),
    (54, "-39/8", "75/4"),
    (55, "-537/112", "151/8"),
    (56, "-36/7", "134/7"),
    (57, "-345/64", "621/32"),
    (84, "-147/16", "207/8"),
    (96, "-39/4", "57/2"),
)
HEADER = ["4p", *(str(p) for p, _, _ in RATES)]
TABLE = Path(__file__).with_suffix(".csv")


def ordinary(name, row):
    _, w, f, out = name.split()
    for choices in product(*("2J" if c == "2" else c for c in out)):
        v = row.copy()
        for i, c in enumerate(w):
            if c != "R" or "J" not in (choices[i - 1], choices[i]):
                continue

            def key(outside):
                sides = []
                for d in (-1, 1):
                    k = (i + (d - 1) // 2) % 4
                    s = w[(i + d) % 4]
                    if f[k] == "1":
                        s = "Q"
                    elif s == "R":
                        s += outside[k]
                        if s == "R0":
                            s += "@" + f[(k + d) % 4]
                    sides.append(s)
                return rx(sides)

            v[key(out)] -= 1
            v[key(choices)] += 1
        yield name + " " + "".join(choices), v


def regular(name, row):
    _, w, f, flags, marks, *tail = name.split()
    bits = iter(tail[0] if tail else "")
    far = {}
    # Each far bit belongs to one G-X side pair on an RR edge.
    for i, c in enumerate(w):
        if c != "X":
            continue
        plain, refined = [], []
        for d in (-1, 1):
            j = (i + d) % 6
            k = (i + (d - 1) // 2) % 6
            other = w[(j + d) % 6]
            s = w[j]
            if f[k] == "1":
                s = "Q"
            elif s == "R":
                if f[(k + d) % 6] == "1":
                    s = "R1"
                elif other == "G":
                    far[j] = "@" + next(bits)
                    s = "R0" + far[j]
                else:
                    s = "RJ" if other == "X" else "R2"
            plain.append("R2" if s == "RJ" else s)
            refined.append(s)
        row[rx(plain)] += 1
        row[rx(refined)] -= 1
    require(next(bits, None) is None, name)

    six = set()
    for i, c in enumerate(marks):
        if c != "4":
            continue
        for d in (-1, 1):
            k = (i + (d - 1) // 2) % 6
            if flags[k] != "1" or marks[(i + d) % 6] == "4":
                continue
            x = (i - 2 * d) % 6
            row["+earX"] += 1 if w[x] == "X" and f[x - 1] == f[x] == "0" else -1
            if flags[(k - d) % 6] == "2":
                row["live24"] -= 1
            elif flags[(k - d) % 6] == "0":
                six.add(i)

    for i, c in enumerate(w):
        j = (i + 1) % 6
        if c == w[j] == "R" and f[i] == "0":
            if marks[i - 1] == "5":
                row["+stripe"] += 1 if f[j] == "1" else -1
            if marks[(j + 1) % 6] == "5":
                row["+stripe"] += 1 if f[i - 1] == "1" else -1
            if f[i - 1] == f[j] == "1":
                row["+stripe"] -= 2
        if c != "R" or six.isdisjoint({(i - 1) % 6, j}):
            continue

        def key(refine):
            sides = []
            for d in (-1, 1):
                a = (i + d) % 6
                k = (i + (d - 1) // 2) % 6
                s = w[a]
                if f[k] == "1":
                    s = "Q" + f[(k + 2 * d) % 6]
                elif s == "X":
                    s += f[(k + d) % 6]
                elif s == "G":
                    s += "6" if refine and a in six else marks[a].replace("-", "2")
                sides.append(s)
            return "a" + "".join(sorted(sides)) + str(int("1" in f)) + far.get(i, "")

        require(row[key(False)] > 0, name, key(False))
        row[key(False)] -= 1
        row[key(True)] += 1


def edges(name, row):
    # At a two-G edge the final pair in the name is the matched
    # order of the second end. Both refinements are made in this order.
    a, b, *match = name.split()
    if "X" in a:
        a, b = a + "@" + b[4], b + "@" + a[4]
    if "G4" not in a + b:
        yield name, row
        return

    def keys(raw, order):
        stem = order or raw[1:3]
        for digits in product(*("46" if x == "4" else x for x in stem[1::2])):
            yield "a" + "".join("G" + x for x in sorted(digits)) + raw[len(stem) + 1:], digits

    left = a[1:5] if match else ""
    right = "".join(c for c in "".join(match) if c in "G012345") if match else ""
    for l, s in keys(a, left):
        for r, t in keys(b, right):
            v = row.copy()
            v[a] += 1
            v[b] += 1
            v[l] -= 1
            v[r] -= 1
            v["live24"] += sum({x, y} == {"2", "6"} for x, y in zip(s, t))
            yield name + " " + l + " " + r, v


def rows():
    for name, row, cost in close.rows():
        if name[0] == "X":
            for display, v in ordinary(name, row):
                yield display, v, cost
        elif name[0] == "a":
            for display, v in edges(name, row):
                yield display, v, cost
        else:
            if name[0] == "R":
                regular(name, row)
            yield name, row, cost


def propose():
    import os

    for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS", "OMP_NUM_THREADS"):
        os.environ[key] = "1"
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix

    cases = dict.fromkeys((tuple(sorted((k, n) for k, n in v.items() if n)), cost)
                          for _, v, cost in rows())
    keys = sorted({k for v, _ in cases for k, _ in v})
    index = {k: i for i, k in enumerate(keys)}
    i, j, a = zip(*[(i, index[k], n) for i, (v, _) in enumerate(cases) for k, n in v])
    matrix = csc_matrix((a, (i, j)), shape=(len(cases), len(keys)))
    objective = [{"X": 77, "E": 296, "A": 0.0001}.get(k, 0) for k in keys]
    bounds = [(0, None) if nonnegative(k) else (None, 0) if k == "xb" else (None, None) for k in keys]
    columns = []
    for p4, _, _ in RATES:
        b = [-cost16(cost, p4) / 16 for _, cost in cases]
        solution = linprog(objective, -matrix, b, bounds=bounds, method="highs")
        require(solution.success, p4)
        col = [Fraction(float(z)).limit_denominator(100000) for z in solution.x]
        den = lcm(16, *(z.denominator for z in col))
        columns.append([den, *(int(z * den) for z in col)])
    with TABLE.open("w", newline="", encoding="ascii") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(HEADER)
        writer.writerows(zip(["den", *keys], *columns))


def read():
    table = {}
    with TABLE.open(encoding="ascii") as source:
        reader = csv.reader(source)
        require(next(reader) == HEADER)
        for key, *values in reader:
            require(key not in table and len(values) == len(RATES), key)
            table[key] = tuple(map(int, values))
    den = table.pop("den")
    for key, values in table.items():
        require(not nonnegative(key) or min(values) >= 0, key)
    require(max(table["xb"]) <= 0, "xb")
    for j, (p4, x, e) in enumerate(RATES):
        d = den[j]
        require(d > 0 and d % 16 == 0, d)
        require(table["X"][j] == d * Fraction(x), p4, "X")
        require(table["E"][j] == d * Fraction(e), p4, "E")
        require(8 * table["A"][j] == d * (24 + 5 * p4), p4, "A")
        require(2 * d + table["X"][j] + 4 * table["E"][j] > 0, p4)
    return den, table


def audit():
    den, table = read()
    count = Counter()
    for name, row, cost in rows():
        count[name[0]] += 1
        active = [(a, table[k]) for k, a in row.items() if a]
        for j, (p4, _, _) in enumerate(RATES):
            got = sum(a * prices[j] for a, prices in active)
            need = cost16(cost, p4) * (den[j] // 16)
            require(got >= need, name, p4, got, need)
    print("PASS local", dict(count), sum(count.values()) * len(RATES), "comparisons")

    total, worst = 0, None
    for h, (p4, _, _) in enumerate(RATES):
        x, e, a = (table[key][h] for key in ("X", "E", "A"))
        for r in range(4, 16):
            cap = r * (119 - r) // 2
            gain = (x + 4 * e) * comb(r, 2) + 4 * e * (r - 3) - 2 * r * a
            for v in range(3, cap + 1):
                j = max(6 + (v > 3), min(i + (2 * v + i - 1) // i for i in range(2, r - 1)))
                need4 = max(0, 24 * v - p4 * j + 6 * p4 - 72)
                slack = gain * v - den[h] // 4 * cap * need4
                require(slack > 0, p4, r, v, j)
                result = Fraction(slack, den[h] * v), p4, r, v
                worst = result if worst is None else min(worst, result)
                total += 1
    print("PASS reducible", total, "comparisons, minimum margin and (4p,r,v)", *worst)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--propose", action="store_true")
    if cli.parse_args().propose:
        propose()
    audit()
