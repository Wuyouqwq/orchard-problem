"""Verify just the new interval 80 through 89, with both cost algorithms."""

import argparse
from verify import run


def compare():
    from curve_bills import PRICES, Charges, delta, revenue, base
    from curve_cover import cap
    from audit_curve import maximum, bounds, check, losses, money

    book = Charges()
    tested = 0
    for n in range(80, 90):
        check(cap(n) == maximum(n))
        for p in PRICES:
            check(revenue(n, p) == money(n, p))
        for m in range(cap(n) + 1):
            U = min(
                base.ordinary(m),
                n * n - 3 * m * (n - m) - 4 - delta(n) - losses().get((n, m), 0),
            )
            for primary in (0, 1):
                charges = book.at_limit(n, m, U if primary else None)
                audit = bounds(n, m, primary)
                for p, v in zip(PRICES, charges, strict=True):
                    check(v == audit[p - 44], n, m, primary, p, v, audit[p - 44])
                    tested += 1
    print("PASS equality at all four prices and both roles", tested)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "--skip-flows",
        action="store_true",
        help="reuse the label cost table checked at 120",
    )
    args = cli.parse_args()
    for part in (
        "polyfan_curve",
        "polyfan_curve_audit",
        "polyfan_peak",
        "polyfan_peak_audit",
        "polyfan_peak_coordinates",
        "audit_fibre",
    ):
        run(part)
    if not args.skip_flows:
        run("fan_labels_costs")
        run("fan_labels_audit")
    run("curve_cover")
    run("audit_curve")
    compare()
    print("PASS local checks at 80 through 89")
