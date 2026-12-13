"""Build just the signed-defect lemmas in a fresh directory and run the examples."""
from verify_modules import verify

MODULES = ("orchard_defect", "orchard_defect_cross", "orchard_defect_counts")


if __name__ == "__main__":
    verify(__doc__, MODULES, ("check_defect.py", "check_defect_odd.py"))
    print("PASS signed defect identities and exact examples")
