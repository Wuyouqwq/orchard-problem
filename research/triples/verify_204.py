"""Replay only 204..206 against the existing certificates.
Use --skip-flows after separately running both contact verifiers.
"""
import argparse
from verify import run


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--skip-flows",action="store_true")
    args=p.parse_args()
    if not args.skip_flows:
        run("check_contact")
        run("check_contact_caps")
    run("chain_data","--tile")
    run("contact_data")
    run("audit_204")
    print("PASS local checks at 204, 205, 206",
          "(allocation replay skipped)" if args.skip_flows else "(including both new flows)")
