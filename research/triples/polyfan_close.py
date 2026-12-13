"""Local prices using the three consecutive G neighbors in polyfan_close.md.

Only fan_local.py and the Python standard library are needed for audit.
The optional proposal uses SciPy.
"""

import argparse
import csv
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, lcm
from pathlib import Path

import fan_local as base
from fan_local import require

# Four times the price, X, E. At all prices A = 3 + 5p/2.
RATES = (
    (28, "-11/2", "18"),
    (48, "-3", "18"),
    (49, "-29/8", "73/4"),
    (50, "-33/8", "37/2"),
    (51, "-285/64", "75/4"),
    (54, "-165/32", "39/2"),
    (56, "-61/11", "20"),
    (60, "-87/14", "21"),
    (64, "-20/3", "22"),
    (96, "-10", "30"),
)
HEADER = ["4p", *(str(p) for p, _, _ in RATES)]
TABLE = Path(__file__).with_suffix(".csv")


def cost16(cost, p4):
    c, q, s = cost
    return 16 * c + 4 * p4 * q + (p4 - 24) * s


def ordinary(name, row):
    _, w, f, out = name.split()
    failures = f.count("1")
    for i, letter in enumerate(w):
        j = (i + 1) % 4
        if f[i] == "1":
            if letter == w[j] == "X":
                row["+opp"] -= 1
            if letter == w[j] == "R" and (
                w != "RRRR" or failures > 1 or out[(i + 2) % 4] == "1"
            ):
                row["+opp"] -= (f[i - 1] + f[j]).count("0")
        if letter != "R":
            continue
        # Refine each R0 by the next failure bit on the far side.
        before, after = [], []
        for d in (-1, 1):
            k = (i + (d - 1) // 2) % 4
            other = w[(i + d) % 4]
            if f[k] == "1":
                side = "Q"
            elif other == "R":
                side = "R" + out[k]
            else:
                side = other
            before.append(side)
            if side == "R0":
                side += "@" + f[(k + d) % 4]
            after.append(side)
        row[base.rx(before)] -= 1
        row[base.rx(after)] += 1
    if failures > 1:
        row["+freeze"] -= row["eQ-R0@0"]
        row["+freeze3"] -= row["eQ-R0@0"]


def regular(name, row):
    _, w, f, flags, marks = name.split()
    # A live ray with two single flags forces the two sectors
    # opposite that ray either both to fail or both to be triangles.
    for i in range(6):
        if (marks[i] == "1" and flags[i - 1] == flags[i] == "1"
                and f[(i + 2) % 6] != f[(i + 3) % 6]):
            return
    bad = str(int("1" in f))
    row["+freeze3"] += min(0, row["cold"])
    if "H" in w and bad == "0":
        row["+freeze"] -= sum(n for key, n in row.items()
                              if key.startswith("aG") and key[2] in "0124" and key[3:5] == "X0")

    # Mark the RX keys and the G,X sides at their incident RR edges.
    targets = []
    for i, letter in enumerate(w):
        if letter != "X":
            continue
        if (f[i] == "1" and w[(i + 1) % 6] == "X"
                and f[i - 1] == f[(i + 1) % 6] == "0"):
            row["+opp"] += 1
        sides = []
        for d in (-1, 1):
            k = (i + (d - 1) // 2) % 6
            j = (i + d) % 6
            r = (j + d) % 6
            if f[k] == "1":
                sides.append(("Q", None))
            elif w[j] != "R":
                sides.append((w[j], None))
            elif f[(k + d) % 6] == "1":
                sides.append(("R1", None))
            elif w[r] != "G":
                sides.append(("R2", None))
            else:
                mark = "2" if marks[r] == "-" else marks[r]
                key = "aG" + mark + "X" + f[(k - d) % 6] + bad
                require(row[key] > 0, name, key)
                sides.append(("R0", key))
        if any(key is not None for side, key in sides):
            targets.append(sides)

    n = sum(key is not None for sides in targets for _, key in sides)
    for bits in product("01", repeat=n):
        choose = iter(bits)
        v = row.copy()
        for sides in targets:
            new = []
            for s, key in sides:
                if key is not None:
                    tag = "@" + next(choose)
                    v[key] -= 1
                    v[key + tag] += 1
                    s += tag
                new.append(s)
            v[base.rx([s for s, key in sides])] += 1
            v[base.rx(new)] -= 1
        if (w == "GRXRXR" and f.count("1") == 1 and "1" in f[2:4]
                and bits == ("0", "0")):
            v["+freeze"] += 1
            if marks[0] == "3":
                v["+freeze3"] += 1
        yield name + " " + "".join(bits), v


def edges(name, row):
    a, b = name.split()[:2]
    if "X" in a:
        for left, right in ((a, b), (b, a)):
            if left[2] in "03" and left[-1] == "1" and right[3:] == "X01":
                row["+freeze"] -= 1
            row[left] += 1
            row[left + "@" + right[4]] -= 1


def rows():
    for name, row, cost in base.get_rows():
        if name[0] == "R":
            for display, v in regular(name, row):
                yield display, v, cost
        else:
            if name[0] == "X":
                ordinary(name, row)
            elif name[0] == "a":
                edges(name, row)
            yield name, row, cost
    yield "limit", Counter({"E": 3, "+opp": -5}), (0, 0, 0)


def nonnegative(key):
    return key in ("A", "E", "owe", "cold", "heat") or key.startswith("+")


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
    objective = [{"X": 93, "E": 360, "A": 0.0001}.get(k, 0) for k in keys]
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
