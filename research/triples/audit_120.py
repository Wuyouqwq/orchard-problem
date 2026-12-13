"""Independent replay for the integer sizes 120 through 179.

Uses the saved slices, not the search or its arithmetic. The price
comparison maximises a quotient on a closed interval. audit_fan_bills
checks the curve caps by a separate max-plus calculation.
"""

import argparse
import csv
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from io import StringIO
from pathlib import Path
from audit_fan_bills import verify

ROOT = Path(__file__).resolve().parent


def check(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def read(name, keys):
    with (ROOT / name).open(encoding="ascii") as inp:
        rows = csv.reader(inp)
        check(next(rows) == keys.split(), name)
        for line in rows:
            yield tuple(map(int, line))


@cache
def money(n, p):
    price = F(p, 4)
    # Four prices, in unscaled units. The combinations below are
    # (ordinary, failed corner). Interpolate their two contributions.
    knots = [
        (11, F(-47, 4), 23),
        (12, F(-27, 2), 24),
        (18, -27, F(69, 2)),
        (24, F(-75, 2), 45),
    ]
    for (a, x, h), (b, y, k) in zip(knots, knots[1:]):
        if a <= price <= b:
            f = n - (6 if n % 3 == 0 else 4)

            def revenue(X, H):
                return n * (n - 1) - (2 + X) * f - 4 * (f - 3) * H

            amount = (
                16
                * ((b - price) * revenue(x, h) + (price - a) * revenue(y, k))
                / (b - a)
            )
            check(amount.denominator == 1, n, p)
            return int(amount)
    raise ArithmeticError(p)


def budget(total, base, t):
    return (
        total - base - (t - 9) ** 2 * base / (9 * (base - 9))
        if base
        else total - t * t / 9
    )


@cache
def quotient(total, base, left, right, a, fee, demand):
    # For B(t)=A-(t-h)^2/d, the derivative of B(t)/(a-t)^2
    # has the sign of A*d - (a-h)*(t-h).
    x, y = F(left, 1000), F(right, 1000)
    check(0 <= x < y < a and fee > 0 and a >= 12 and demand > 0)
    h = 9 if base else 0
    width = F(9 * (base - 9), base) if base else F(9)
    critical = h + (total - base) * width / (a - h)
    t = max(x, min(y, critical))
    draw = fee * (a - 9) * budget(total, base, t) / (a - t) ** 2
    check(
        1001 * draw <= 1000 * demand and draw < demand,
        total,
        base,
        x,
        y,
        a,
        fee,
        demand,
        t,
        draw,
    )
    return (demand - draw) / 16


def maximum(n):
    return max(m for m in range(n) if m < 4 * (n - m) + 14)


def audits():
    return replay(120, 179, maximum, money, verify, "fan_fees.csv", "fan_120.csv")


def replay(start, stop, maximum, revenue, check_records, fees_file, rows_file):
    """Check an interval with its own size cutoff, prices and bill calculation."""
    rates = {}
    for p, a, z in read(fees_file, "P a cost"):
        check(
            (p, a) not in rates and z > 0 and 44 <= p <= 96 and 12 <= a <= 145, p, a, z
        )
        rates[p, a] = z
    groups = defaultdict(list)
    for a, b, c, d, t, x, y, p, z in read(
        rows_file, "first last low high top left right P need"
    ):
        check(start <= a <= b <= stop and 0 <= c <= d <= b and 12 <= t <= b)
        check(c == 0 or (c >= 18 and c * c > 9 * b))
        check(0 <= x < y and 44 <= p <= 96 and z > 0)
        groups[a, b, c, d, t].append((x, y, p, z))
    rates_used = set()
    records = set()
    coverage = set()
    visits = defaultdict(list)
    all_gaps = []
    for key, rows in groups.items():
        a, b, c, d, t = key
        end = 0
        gaps = []
        for x, y, p, z in rows:
            check(x == end, "adjacency", key, x, end)
            end = y
            for r in range(12, t + 1):
                if (p, r) in rates:
                    rates_used.add((p, r))
                    gaps.append(quotient(b, c, x, y, r, rates[p, r], z))
        check(
            end >= (9000 if c else 0) and budget(b, c, F(end, 1000)) <= 0, "reach", key
        )
        all_gaps.extend(gaps)
        for n in range(a, b + 1):
            cap = maximum(n)
            for m in range(c, min(cap, d) + 1):
                check((n, m) not in coverage, "duplicate", n, m)
                coverage.add((n, m))
                top = min(m, n - m + 9) if c else m
                check(top <= t and (not c or m * m > 9 * n))
                for x, y, p, z in rows:
                    remaining = revenue(n, p) - z
                    check(remaining >= 0, "first", n, m, p, z)
                    if c:
                        records.add((n, m, 1, p, remaining))
                    for r in range(12, top + 1):
                        records.add((n, r, 0, p, rates.get((p, r), 0)))
                visits[n].append(
                    (
                        m,
                        len(rows),
                        len(gaps),
                        min(z for x, y, p, z in rows),
                        min(gaps, default=None),
                    )
                )
    domain = {(n, m) for n in range(start, stop + 1) for m in range(maximum(n) + 1)}
    check(coverage == domain, "missing sizes", sorted(domain - coverage)[:10])
    check(rates_used == set(rates), "rate domain")
    print("PASS independent bill checks", check_records(sorted(records)))
    output = StringIO()
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(
        "n,cap,cases,intervals,quadratics,minimum_demand,minimum_slack,result".split(
            ","
        )
    )
    for n in range(start, stop + 1):
        vals = visits[n]
        ms, intervals, quadratics, demands, gaps = zip(*vals)
        check(sorted(ms) == list(range(max(ms) + 1)))
        writer.writerow(
            (
                n,
                max(ms),
                len(ms),
                sum(intervals),
                sum(quadratics),
                F(min(demands), 16),
                min(g for g in gaps if g is not None),
                "PASS",
            )
        )
    print(
        f"PASS {start}..{stop}",
        len(coverage),
        "size cases,",
        len(all_gaps),
        "positive comparisons,",
        sum(row[2] for v in visits.values() for row in v),
        "with multiplicity",
    )
    print(
        "minimum demand",
        F(min(row[3] for v in visits.values() for row in v), 16),
        "minimum quotient slack",
        min(all_gaps),
    )
    return output.getvalue()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write every-fan-n.csv")
    args = parser.parse_args()
    raw = audits()
    target = ROOT / "every-fan-n.csv"
    if args.write:
        target.write_text(raw, encoding="ascii", newline="\n")
    else:
        check(target.read_text(encoding="ascii") == raw, target.name)
