"""Check the larger curvature price in polyfan_curve.md.

The standard library suffices to verify the stored prices.
Only the optional proposal step needs SciPy.
"""

import argparse
import csv
from collections import Counter
from fractions import Fraction
from math import comb, lcm
from pathlib import Path

import polyfan_80 as base
from fan_local import require
from polyfan_close import nonnegative

# Four times p, X, E. At all prices u=p-7 and A=3p-1.
RATES = (
    (36, "-3", "17"),
    (40, "-3", "17"),
    (44, "-3", "17"),
    (45, "-3", "17"),
    (46, "-3", "17"),
    (47, "-3", "17"),
    (48, "-33/16", "269/16"),
    (49, "-31/32", "531/32"),
    (50, "9/80", "1311/80"),
    (51, "35/52", "851/52"),
    (52, "14/13", "213/13"),
    (53, "325/272", "2245/136"),
    (54, "43/45", "1507/90"),
    (56, "37/90", "3103/180"),
    (58, "-2/15", "266/15"),
    (59, "-35/104", "3737/208"),
    (60, "-19/52", "1889/104"),
    (64, "-25/52", "1971/104"),
    (72, "-7/8", "247/12"),
    (80, "-11/8", "89/4"),
    (84, "-79/40", "116/5"),
    (88, "-109/40", "121/5"),
    (92, "-139/40", "126/5"),
    (96, "-4", "131/5"),
)
HEADER = ["4p", *(str(p) for p, _, _ in RATES)]
TABLE = Path(__file__).with_suffix(".csv")


def rows():
    # Cost in the basis 1, p, u, d3, d4.
    for name, v, (fixed, price, s) in base.rows():
        curvature = d3 = d4 = 0
        if name[0] == "G":
            curvature = s // 2
        if name[0] == "R":
            _, w, f, flags, marks, *_ = name.split()
            if w == "GRRRXR" and f == "000000":
                v["+fork"] += 1
            else:
                v["+fork"] -= sum(
                    w[i - 1] == w[i] == w[(i + 1) % 6] == "R" and f[i - 1] == f[i] == "0"
                    for i in range(6)
                )

            for i, c in enumerate(flags):
                j = (i + 1) % 6
                if c != "1" or (marks[i] == "4") == (marks[j] == "4"):
                    continue
                live = i if marks[i] != "4" else j
                if marks[live] == "5":
                    d4 -= 1
                elif flags[live - 1] == flags[live] == "1":
                    curvature -= 1
                else:
                    d3 -= 1
            require(s == d3 + 2 * (curvature + d4), name)
        yield name, v, (fixed, price, curvature, d3, d4)


def cost16(cost, p4):
    c, q, k, d3, d4 = cost
    return 16 * c + 4 * p4 * q + 4 * (p4 - 28) * k + 8 * d3 + 2 * (p4 - 24) * d4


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
        require(4 * table["A"][j] == d * (3 * p4 - 4), p4, "A")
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
        for r in range(4, 14):
            cap = r * (89 - r) // 2
            gain = (x + 4 * e) * comb(r, 2) + 4 * e * (r - 3) - 2 * r * a
            for v in range(8, cap + 1):
                j = max(6 + (v > 3), min(i + (2 * v + i - 1) // i for i in range(2, r - 1)))
                need4 = max(0, 24 * v - p4 * j + 9 * p4 - 168)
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
