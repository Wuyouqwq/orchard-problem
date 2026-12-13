"""Check sizes 90 through 119 without running the older interval checks."""

import argparse
from verify import run


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "--skip-flows", action="store_true", help="reuse checked label prices"
    )
    args = cli.parse_args()
    for part in (
        "polyfan_cubic",
        "polyfan_audit",
        "polyfan_close",
        "polyfan_close_audit",
        "polyfan_80",
        "polyfan_80_audit",
    ):
        run(part)
    if not args.skip_flows:
        run("fan_labels_costs")
        run("fan_labels_audit")
    run("close_cover")
    run("audit_close")
    print("PASS local checks at 90 through 119")
