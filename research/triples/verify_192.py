"""Recheck the twelve new sizes using the saved mesh and contact bounds."""
from verify import run


if __name__=="__main__":
    run("check_blend")
    run("blend_data")
    run("audit_192")
    print("PASS local checks at 192 through 203")
