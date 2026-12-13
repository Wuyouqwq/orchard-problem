"""Recheck just the 180..191 extension. Earlier mesh profiles are inputs."""
from argparse import ArgumentParser
from verify import run


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--skip-flows", action="store_true",
                   help="use the checked label fees without redoing the two large flow checks")
    args = p.parse_args()
    run("check_five")
    if not args.skip_flows:
        run("five_labels")
        run("five_labels", "--reverse")
    run("five_data")
    run("bridge_data")
    run("audit_180")
    print("PASS local checks at 180 through 191")
