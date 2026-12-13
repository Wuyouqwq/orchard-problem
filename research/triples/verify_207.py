"""Check only 207..209 against the existing rank and profile data.

By default replay the two directions of every new allocation. Use
--skip-flows if check_price_24.py was already checked independently.
"""
import argparse
from verify import run


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-flows",action="store_true")
    args=parser.parse_args()
    if not args.skip_flows:
        run("check_price_24")
    run("chain_data","--slice")
    run("audit_207")
    print("PASS local checks at 207, 208, 209",
          "(allocation replay skipped)" if args.skip_flows else "(including both new flows)")
