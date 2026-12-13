"""Independent replay of the closed intervals immediately below 120.

Use prices from the checked local table, count the raw pairs on a closed
coset and re-evaluate every curve ceiling by an inverted convolution.
"""

from functools import cache
import argparse
import csv
from fractions import Fraction as F

from audit_120 import ROOT, check, read, replay
import audit_fan_bills as bills

START, END = 90, 119


def maximum(n):
    return max(m for m in range(n) if m < 4 * (n - m) + 14)


@cache
def closed(n):
    # All nominal triples plus all possible tangent incidences plus
    # triples using two points outside. Ignoring flexes helps the upper bound.
    need = n * (n - 1) - 2 * (n - 4 - 2 * (n % 3 == 0))
    return max(
        m
        for m in range(maximum(n) + 1)
        if m * (m - 3) + 6 * m + 3 * (n - m) * (n - m - 1) >= need
    )


@cache
def prices():
    with (ROOT / "polyfan_80.csv").open(encoding="ascii") as src:
        table = {key: list(map(int, row)) for key, *row in csv.reader(src)}
    out = {}
    for p, x, e, a, den in zip(
        *(table[k] for k in ("4p", "X", "E", "A", "den")), strict=True
    ):
        check(den > 0 and 16 * a == den * (10 * p + 48) and p not in out)
        out[p] = F(16 * x, den), F(16 * e, den)
    return out


@cache
def money(n, p):
    points = prices()
    lo = max(i for i in points if i <= p)
    hi = min(i for i in points if i >= p)

    def rate(i):
        a, b = points[lo][i], points[hi][i]
        value = (a * (hi - p) + b * (p - lo)) / (hi - lo) if lo < hi else a
        return -((-value.numerator) // value.denominator)

    defect = n - 6 if n % 3 == 0 else n - 4
    return (
        16 * (n * (n - 1) - 2 * defect) - rate(0) * defect - 4 * rate(1) * (defect - 3)
    )


@cache
def losses():
    saved = {}
    for n, m, k, w, *_ in read("close_cut.csv", "n m k w M H s"):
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


def check_records(records):
    def valid(n, m):
        return START <= n <= END and m <= maximum(n)

    def bounds(n, m, primary):
        return bills.at_limit(
            n, m, closed(n), losses().get((n, m), 0) if primary else None
        )

    return bills.verify(records, valid, bounds)


def audits():
    return replay(
        START, END, maximum, money, check_records, "close_fees.csv", "close_rows.csv"
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true", help="write every-close-n.csv")
    args = cli.parse_args()
    raw = audits()
    target = ROOT / "every-close-n.csv"
    if args.write:
        target.write_text(raw, encoding="ascii", newline="\n")
    else:
        check(target.read_text(encoding="ascii") == raw, target.name)
