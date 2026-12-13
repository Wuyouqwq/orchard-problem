"""Recheck the 120..179 extension without rebuilding older intervals."""

import argparse
from verify import run


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--skip-flows", action="store_true", help="use the saved integer label bounds"
    )
    args = parser.parse_args()
    for part in (
        "polyfan_cubic",
        "polyfan_audit",
        "fan_local",
        "polyfan_local_audit",
        "polyfan_split",
        "deep_cut_base",
    ):
        run(part)
    if not args.skip_flows:
        run("fan_labels_costs")
        run("fan_labels_audit")
    run("fan_cover")
    run("audit_120")
    print("PASS local checks at 120 through 179")
