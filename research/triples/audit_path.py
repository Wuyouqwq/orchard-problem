"""Independent price and incidence replay at 75 through 79.

No NumPy or generator imports. Resolve charges from label capacities,
then recurse on the largest class. Check every integer class size.
"""

import argparse
from functools import cache
from fractions import Fraction

import audit_curve as curve
import audit_fan_bills as bills
from audit_120 import ROOT, check, read, replay
from audit_path_bounds import ROWS

LOW = (57, 54, 57, 60, 60)
HIGH = (61, 60, 62, 62, 64)


def maximum(n):
    return LOW[n - 75]


@cache
def circle(n):
    f = n - 4 - 2 * (n % 3 == 0)
    h = max(
        x
        for x in range(n - 8)
        if x * (x + 3) + 3 * (n - x) * (n - x - 1) >= n * (n - 1) - 2 * f
    )
    check(h == (n + 3) // 2)
    return h


@cache
def full(n, m):
    k = n - m
    f = n - 4 - 2 * (n % 3 == 0)
    N = m // 2
    none = (0,) * len(bills.PRICES)
    if m % 2 or N < 8 or (N - k) * (k - 1) > f:
        return none
    if m > circle(n):
        best = max(
            3 * p + d
            for d in range(3)
            for p in range(N + 1)
            if 2 * p + d <= N and 3 * p + d <= N + 8
        )
        need = N * (N + 1) // 2 + 2 * N * k - k * (k - 1) - f
        if best * k + 2 * N < need:
            return none
    part = curve.amounts(bills.strip(N), N * (N - 5) // 2, -1)
    if m <= circle(n) and N >= 12:
        a = bills.capacities(N, N, True)
        extra = curve.amounts(a, a[-1], -1)
        part = tuple(x + y for x, y in zip(part, extra, strict=True))
    return part


def pure(m):
    return m * (m - 1) if m < 17 else m * m - 3 * m + 6


def budget(n, m, w):
    return min(pure(m), n * n - 3 * m * (n - m) - 4 - 2 * (n % 3 == 0) - w)


@cache
def bound(n, m, L):
    if m < 12:
        return (0,) * len(bills.PRICES)
    v = bills.capacities(m, min(circle(n), m))
    part = curve.amounts(v, pure(m) // 6, L)
    return tuple(map(max, zip(full(n, m), part, strict=True)))


def bounds(n, m, primary):
    return bound(n, m, (budget(n, m, 0) if primary else pure(m)) // 6)


def allbills(records):
    return bills.verify(
        records, lambda n, m: 75 <= n <= 79 and 0 <= m <= maximum(n), bounds
    )


def lower():
    return replay(
        75, 79, maximum, curve.money, allbills, "path_fees.csv", "path_rows.csv"
    )


def class_costs(one, L, A, S, limit=None):
    """Independent DP at p=12 in original units, returned in sixteenths."""
    A = min(A, one[-1], L)
    cap = 10**7
    j = [0] * 8 + [
        next(j for j, c in enumerate(one, 6) if c >= x) for x in range(8, A + 1)
    ]
    fees = [0]
    options = []
    for v in range(1, A + 1):
        fees.append(
            min(
                (
                    fees[v - w]
                    + max(12 * j[w] - 66, 6 * w - limit if limit is not None else 0)
                    for w in range(8, v + 1)
                ),
                default=cap,
            )
        )
        if v >= 8 and fees[v] < 6 * v:
            options.append((v, v + j[v] + 3, 6 * v - fees[v]))

    @cache
    def best(size, room):
        val = 0
        for x, weight, cost in options:
            if size < x or room < weight:
                break
            val = max(val, cost + best(min(x, S - x), room - weight))
        return val

    return 16 * best(A, L)


def price(n, m, L, A, S):
    ordinary = class_costs(bills.capacities(m, min(m, circle(n))), L, A, S)
    return max(full(n, m)[4], ordinary)


def tangent(r, d, z):
    # The discrete tangent to the ordered-pair cost at floor(r/d).
    i = r // d
    return (d - z % d) * i * (i - 1) + (z % d) * i * (i + 1) + 2 * i * d * (z // d - i)


def packing(n, m, quotes, d=22, base=96, slope=144):
    k = n - m
    best = max(quotes.values())
    for x, fee in quotes.items():
        check(x >= d or fee <= 0)
        if d <= x <= k + 27 - d:
            check(fee <= base + (x - d) * slope, n, m, x)
    if 2 * d > k + 27:
        return best
    for r in range(2, 33):
        x = 9 * r
        y = (d - 9) * r
        check(0 < y // k and x // m <= y // k)
        for z in range(9 * r * r + 2):
            if tangent(x, m, x) + tangent(y, k, y + z) > 9 * r * (r - 1):
                break
            check(r < 32, n, m, r)
            best = max(best, r * base + z * slope)
        else:
            raise ArithmeticError((n, m, r))
    return best


HEADER = "n m k w M H s length A S primary secondary funds"


def independent():
    data = read("path_middle.csv", HEADER)
    expected = {
        (n, m) for n in range(75, 80) for m in range(maximum(n) + 1, HIGH[n - 75])
    }
    small = set()
    slack = []
    for n, m, k, w, M, H, s, length, A, S, main, other, funds in data:
        check(n == m + k and (n, m) in expected)
        expected.remove((n, m))
        check(0 <= w and w % 3 == 0 and (w == 0 or m >= 3 * k))
        L = budget(n, m, w) // 6
        if length:
            first, T, targets = ROWS[n]
            check(
                T == length
                and first <= m < first + len(targets)
                and targets[m - first] == (A, S)
            )
            small.add((n, m))
            charge = price(n, m, L, A, S)
        else:
            check(A == S == 0)
            charge = bound(n, m, L)[4]
        check(main == charge, n, m, main, charge)
        quotes = {a: bounds(n, a, 0)[4] for a in range(12, k + 10)}
        check(other == packing(n, m, quotes), n, m)
        check(funds == curve.money(n, 48) > main + other, n, m)
        slack.append((Fraction(funds - main - other, 16), n, m))
    check(
        not expected
        and small
        == {
            (n, m)
            for n, (lo, _, targets) in ROWS.items()
            for m in range(lo, lo + len(targets))
        }
    )
    print(
        "PASS independent middle",
        len(slack),
        "rows",
        len(small),
        "class bills, minimum slack",
        min(slack),
    )
    return HIGH


def audits(write=False):
    raw = lower()
    target = ROOT / "every-path-n.csv"
    if write:
        target.write_text(raw, encoding="ascii", newline="\n")
    else:
        check(target.read_text(encoding="ascii") == raw, target.name)
    independent()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true", help="write every-path-n.csv")
    audits(p.parse_args().write)
