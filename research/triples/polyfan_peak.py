"""One additional price at p=12. See polyfan_peak.md.

Only the optional proposal step needs SciPy. The local rows refine
polyfan_curve.py without modifying that certificate.
"""

import argparse
import csv
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, lcm
from pathlib import Path

import polyfan_curve as base
from fan_local import require
from polyfan_close import nonnegative

TABLE = Path(__file__).with_suffix(".csv")
HEADER = ["4p", "48"]
X_PRICE, E_PRICE, A_PRICE = Fraction(-42, 11), Fraction(373, 22), 35


def two_sides(a, b):
    return "zz" + "".join(sorted((a, b)))


def ordinary(name, v):
    _, w, f, _, outside = name.split()
    q = f.count("1")
    code = []
    for i, c in enumerate(w):
        j = (i + 1) % 4
        if f[i] == "1":
            code.append("Q")
            if q > 1 and (c + w[j]).count("R") == 1:
                v["+arctic"] -= 1
            if c == w[j] == "R" and (w != "RRRR" or q > 1 or outside[(i + 2) % 4] == "1"):
                v["+xext"] -= 1
            if w == "RRRR" and q == 1 and outside[(i + 2) % 4] == "0":
                if outside[i - 1] in "02" and outside[j] in "02":
                    v["+xext"] += 1
        elif c == w[j] == "R" and outside[i] in "01":
            code.append(outside[i])
        else:
            code.append("D")
    for i, c in enumerate(code):
        if c == "0":
            v[two_sides(code[i - 1], code[(i + 1) % 4])] += 1


def mixed(mark, i, d):
    return "6" if mark[i] == "4" and mark[(i + d) % 6] in "15" else mark[i].replace("-", "2")


def ordinary_ray(w, f, mark, i, bits, v):
    # The two side codes at the X end of this edge.
    keys, code, far_bits = [], [], {}
    for d in (-1, 1):
        j = (i + d) % 6
        k = (i + (d - 1) // 2) % 6
        a = (i + 2 * d) % 6
        key = None
        if f[k] == "1":
            s = "Q"
        elif w[j] != "R":
            s = "D"
        elif f[(k + d) % 6] == "1":
            s = "1"
        elif w[a] == "G":
            s = "0"
            bad = str(int("1" in f))
            far_bits[d] = next(bits)
            key = "aG" + mixed(mark, a, d) + "X" + f[(k - d) % 6] + bad + "@" + far_bits[d]
        else:
            s = "D"
        keys.append(key)
        code.append(s)
    for side, key in enumerate(keys):
        if key:
            require(v[key] > 0, w, f, mark, i, key)
            v[key] -= 1
            v[key + code[1 - side]] += 1

    if f[i - 1] == f[i] == "1":
        v["+arctic"] -= (w[i - 1] + w[(i + 1) % 6]).count("R")
    elif f[i - 1] != f[i]:
        # A boundary neighbor of a possible one-ordinary quadrilateral.
        d = 1 if f[i] == "0" else -1
        k = (i + (d - 1) // 2) % 6
        if w[(i - d) % 6] == "R" and w[(i - 2 * d) % 6] in "GR" and f[(k - 2 * d) % 6] == "0":
            if not (w[(i + d) % 6] == "R" and w[(i + 2 * d) % 6] in "RG"
                    and all(f[(k + a * d) % 6] == "0" for a in (1, 2, 3))):
                v["+xext"] -= 1
    elif w[i - 1] == w[(i + 1) % 6] == "R":
        # An interior neighbor. Either orientation can put the G apex in the middle.
        for d in (-1, 1):
            k = (i + (d - 1) // 2) % 6
            if w[(i + 2 * d) % 6] != "G" or f[(k - 2 * d) % 6] == "1":
                continue
            # Across the two RR bases, the other interior corner has a
            # triangle at X, and the boundary corner has the failure.
            if far_bits[d] != "0" or far_bits.get(-d, "1") != "1":
                continue
            far = w[(i + 3) % 6]
            if not (w[(i - 2 * d) % 6] in "GR" and f[(k - 3 * d) % 6] == "0"
                    and (far == "G" or far == "R" and mark[(i + 2 * d) % 6] in "35")):
                v["+xext"] -= 1
                break


def regular(name, v):
    _, w, f, _, marks, *tail = name.split()
    bits = iter(tail[0] if tail else "")
    v["+arctic"] += v["+freeze"]
    for i, c in enumerate(w):
        j = (i + 1) % 6
        if c == "X":
            ordinary_ray(w, f, marks, i, bits, v)
        if f[i] == "1" and c == w[j] == "R" and not (
            w[i - 1] in "GR" and w[(j + 1) % 6] in "GR"
            and f[i - 1] == f[j] == f[i - 2] == f[(j + 1) % 6] == "0"
        ):
            v["+xext"] -= 1
    require(next(bits, None) is None, name)


def edges(name, v):
    v["+arctic"] += v["+freeze"]
    if "X" not in name:
        yield name, v
        return
    a, b = [k for k, n in v.items() for _ in range(-n) if k.startswith("aG")]
    for x, y in product("Q" if a[4] == "1" else "01D", "Q" if b[4] == "1" else "01D"):
        row = v.copy()
        row[a] += 1
        row[b] += 1
        row[a + x] -= 1
        row[b + y] -= 1
        row[two_sides(x, y)] -= 1
        yield name + " " + x + y, row


def rows():
    for name, v, cost in base.rows():
        need = base.cost16(cost, 48)
        if name[0] == "a":
            for display, row in edges(name, v):
                yield display, row, need
        else:
            if name[0] == "X":
                ordinary(name, v)
            elif name[0] == "R":
                regular(name, v)
            yield name, v, need
    for key in ("+xext", "+arctic"):
        yield "limit " + key, Counter({"E": 3, key: -5}), 0


def propose():
    import os

    for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
        os.environ[key] = "1"
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix

    cases = dict.fromkeys((tuple(sorted((k, n) for k, n in row.items() if n)), cost)
                          for _, row, cost in rows())
    keys = sorted({k for row, _ in cases for k, n in row})
    index = {k: i for i, k in enumerate(keys)}
    i, j, a = zip(*[(i, index[k], n) for i, (row, _) in enumerate(cases) for k, n in row])
    matrix = csc_matrix((a, (i, j)), shape=(len(cases), len(keys)))
    bounds = [(0, None) if nonnegative(k) else (None, 0) if k == "xb" else (None, None) for k in keys]
    objective = [{"X": 76, "E": 292, "A": 0.0001}.get(k, 0) for k in keys]
    sol = linprog(objective, -matrix, [-c / 16 for _, c in cases], bounds=bounds, method="highs")
    require(sol.success)
    numbers = [Fraction(float(v)).limit_denominator(100000) for v in sol.x]
    den = lcm(16, *(x.denominator for x in numbers))
    with TABLE.open("w", encoding="ascii", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(HEADER)
        writer.writerow(["den", den])
        for k, x in zip(keys, numbers):
            writer.writerow([k, int(den * x)])


def audit():
    table = {}
    with TABLE.open(encoding="ascii") as source:
        reader = csv.reader(source)
        require(next(reader) == HEADER)
        for k, v in reader:
            require(k not in table, k)
            table[k] = int(v)
    den = table.pop("den")
    require(den > 0 and den % 16 == 0)
    require(table["X"] == den * X_PRICE and table["E"] == den * E_PRICE and table["A"] == den * A_PRICE)
    require(table["xb"] <= 0)
    for k, amount in table.items():
        require(not nonnegative(k) or amount >= 0, k)
    counts = Counter()
    for name, row, need in rows():
        counts[name[0]] += 1
        got = sum(a * table[k] for k, a in row.items() if a)
        require(16 * got >= den * need, name, got, need)
    print("PASS local", dict(counts), sum(counts.values()), "comparisons")

    total, least = 0, None
    for r in range(4, 14):
        cap = r * (89 - r) // 2
        pay = (table["X"] + 4 * table["E"]) * comb(r, 2) + 4 * table["E"] * (r - 3) - 2 * r * table["A"]
        for v in range(8, cap + 1):
            j = min(h + (2 * v + h - 1) // h for h in range(2, r - 1))
            slack = v * pay - cap * den * max(0, 6 * v - 12 * j + 66)
            require(slack > 0, r, v)
            test = (Fraction(slack, v * den), r, v)
            least = min(least, test) if least is not None else test
            total += 1
    print("PASS reducible", total, "comparisons, minimum margin and (r,v)", *least)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--propose", action="store_true")
    if parser.parse_args().propose:
        propose()
    audit()
