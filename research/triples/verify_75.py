"""Replay the interval 75 through 79 and cross-check all charges."""

import argparse

from verify import run


def compare():
    import path_bills as bills
    import audit_path as audit

    tests = 0
    for n in range(75, 80):
        audit.check(
            bills.low(n) == audit.maximum(n)
            and bills.middle(n) + 1 == audit.HIGH[n - 75]
        )
        for p in bills.PRICES:
            audit.check(bills.revenue(n, p) == audit.curve.money(n, p), n, p)
        for m in range(bills.low(n) + 1):
            for primary in (0, 1):
                U = bills.allowance(n, m) if primary else bills.base.ordinary(m)
                charges = bills.amount(n, m, U)
                values = audit.bounds(n, m, primary)
                for p, z in zip(bills.PRICES, charges, strict=True):
                    audit.check(
                        z == values[p - 44], n, m, primary, p, z, values[p - 44]
                    )
                    tests += 1
    print("PASS both cost algorithms at five prices and both roles", tests)


def transitions():
    from audit_fibre import audit_early
    from audit_path import HIGH, maximum, check, read, HEADER

    middle = [(n, m) for n, m, *_ in read("path_middle.csv", HEADER)]
    sizes = {}
    for n, start, count in audit_early():
        bottom = maximum(n) + 1
        steps = [m for x, m in middle if x == n]
        check(start == HIGH[n - 75] and steps == list(range(bottom, start)))
        check(bottom + len(steps) + count == 70)
        sizes[n] = (bottom, len(steps), count)
    check(sorted(sizes) == list(range(75, 80)))
    print("PASS path intervals", sizes)
    return sizes


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "--skip-flows", action="store_true", help="reuse the label table checked at 120"
    )
    args = cli.parse_args()
    if not args.skip_flows:
        run("fan_labels_costs")
        run("fan_labels_audit")
    for part in (
        "polyfan_curve",
        "polyfan_curve_audit",
        "polyfan_peak",
        "polyfan_peak_audit",
        "polyfan_peak_coordinates",
        "audit_segment",
        "audit_path_bounds",
        "path_cover",
        "audit_path",
    ):
        run(part)
    compare()
    transitions()
    print("PASS local checks at 75 through 79")
