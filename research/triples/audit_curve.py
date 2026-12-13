"""Independent check of the prices and intervals in threshold-80.md.

Instead of minimising costs at a fixed vertex count, maximise the
available number of vertices at a fixed sum of labels and part count.
No import of the certificate generator or NumPy is needed.
"""

from functools import cache
import argparse
import csv
from fractions import Fraction
from math import floor

from audit_120 import ROOT, check, read, replay
import audit_fan_bills as bills

START, END = 80, 89
MAXIMA = (62, 66, 65, 67, 69, 69, 71, 72, 73, 73)


def maximum(n):
    return MAXIMA[n - START]


@cache
def closed(n):
    need = n * (n - 1) - 2 * (n - 4 - 2 * (n % 3 == 0))
    check(n - maximum(n) >= 9)
    h = max(
        m
        for m in range(maximum(n) + 1)
        if m * (m + 3) + 3 * (n - m) * (n - m - 1) >= need
    )
    check(h == (n + 3) // 2)
    return h


@cache
def prices():
    rates = {}
    for name in ("curve", "peak"):
        with (ROOT / f"polyfan_{name}.csv").open(encoding="ascii") as f:
            table = {key: list(map(int, values)) for key, *values in csv.reader(f)}
        for p, x, e, a, den in zip(
            *(table[key] for key in ("4p", "X", "E", "A", "den")), strict=True
        ):
            check(den > 0 and 4 * a == (3 * p - 4) * den)
            if (p == 48) == (name == "peak"):
                check(p not in rates)
                rates[p] = Fraction(x, den), Fraction(e, den)
    return rates


@cache
def money(n, p):
    x, e = prices()[p]
    f = n - 4 - 2 * (n % 3 == 0)
    check(e >= 0 and 2 + x + 4 * e > 0)
    return floor(16 * (n * (n - 1) - 2 * f - f * x - 4 * (f - 3) * e))


@cache
def losses():
    saved = {}
    for n, m, k, w, *_ in read("curve_cut.csv", "n m k w M H s"):
        check(n == m + k and w >= 0 and w % 3 == 0 and (n, m) not in saved)
        saved[n, m] = w
    check(
        set(saved)
        == {
            (n, n - k)
            for n in range(START, END + 1)
            for k in range(1, n + 1)
            if 3 * k <= n - k <= maximum(n)
        }
    )
    return saved


@cache
def states(one, total):
    """q = sum(2*j-17). One state (q,t,V) covers all v in [8*t,V].

    At fixed q keep only increasing V as the part count t increases.
    The j sum is (q+17*t)/2, and the cost is 2*P*q+(672-2*P)*t.
    Both increase with t. For any feasible v using t parts, t0 =
    ceil(v/one[-1]) <= t parts suffice using only the final label
    count. At a larger q than this witness, both quantities are worse.
    """
    check(all(a <= b for a, b in zip(one, one[1:])))
    if one[-1] < 8 or total < 8:
        return ()
    check(len(one) >= 4 and one[2] < 8)
    limit = (2 * (len(one) + 5) - 17) * ((total + one[-1] - 1) // one[-1])
    options = [
        (2 * j - 17, v)
        for j, v in enumerate(one, 6)
        if j >= 9 and v >= 8 and v > one[j - 7]
    ]
    rows = [[(0, 0)]]
    out = []
    for q in range(1, limit + 1):
        ends = {}
        for cost, size in options:
            if cost > q:
                break
            for t, v in rows[q - cost]:
                if 8 * (t + 1) <= total:
                    ends[t + 1] = max(ends.get(t + 1, 0), min(total, v + size))
        row = []
        covered = 0
        for t, v in sorted(ends.items()):
            if v > covered:
                row.append((t, v))
                out.append((q, t, v))
                covered = v
        rows.append(row)
    return tuple(out)


@cache
def amounts(one, total, budget):
    cells = states(one, total)
    if budget >= 0:
        feasible = [0] * (total + 2)
        for q, t, end in cells:
            check((q + t) % 2 == 0)
            hi = min(end, budget - 3 - (q + 17 * t) // 2)
            if hi >= 8 * t:
                feasible[8 * t] += 1
                feasible[hi + 1] -= 1
        prev = [0] * (total + 1)
        active = 0
        for i in range(1, total + 1):
            active += feasible[i]
            prev[i] = i if active else prev[i - 1]
    lines = {0: 0}
    for q, t, end in cells:
        v = prev[end] if budget >= 0 else end
        if v >= 8 * t:
            slope = 2 * (q - t)
            lines[slope] = max(lines.get(slope, 0), 96 * v - 672 * t)
    return tuple(max(b - p * a for a, b in lines.items()) for p in bills.PRICES)


@cache
def bounds(n, m, primary):
    if m < 12:
        return (0,) * len(bills.PRICES)
    ordinary = m * (m - 1) if m < 17 else m * (m - 3) + 6
    f = n - 4 - 2 * (n % 3 == 0)
    k = n - m
    allowed = ordinary
    if primary:
        allowed = min(ordinary, n * (n - 1) + f - 3 * m * k - losses().get((n, m), 0))
    check(allowed >= 0, n, m)
    main = amounts(bills.capacities(m, min(m, closed(n))), ordinary // 6, allowed // 6)
    N = m // 2
    if m % 2 or N < 8 or (N - k) * (k - 1) > f:
        return main
    pair = amounts(bills.strip(N), N * (N - 5) // 2, -1)
    if N >= 12 and m <= closed(n):
        circle = bills.capacities(N, N, True)
        extra = amounts(circle, circle[-1], -1)
        pair = tuple(a + b for a, b in zip(pair, extra))
    return tuple(map(max, zip(main, pair)))


def check_records(records):
    def valid(n, m):
        return START <= n <= END and m <= maximum(n)

    return bills.verify(records, valid, bounds)


def audits():
    return replay(
        START, END, maximum, money, check_records, "curve_fees.csv", "curve_rows.csv"
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true", help="write every-curve-n.csv")
    args = cli.parse_args()
    raw = audits()
    target = ROOT / "every-curve-n.csv"
    if args.write:
        target.write_text(raw, encoding="ascii", newline="\n")
    else:
        check(target.read_text(encoding="ascii") == raw, target.name)
