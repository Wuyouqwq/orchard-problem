"""Verify only the large-cubic lower bounds at 120 through 150."""
from verify_modules import verify

if __name__ == "__main__":
    verify(__doc__, ["orchard_deep_cut_data", "orchard_deep_cut_scan", "orchard_deep_cut"],
           ["deep_cut_base.py"])
