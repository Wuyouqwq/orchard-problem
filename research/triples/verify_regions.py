"""Verify the size-independent large-cubic exclusions using Lean 4.36.0."""
from verify_modules import verify

MODULES = (
    "orchard_losses",
    "orchard_uniform",
    "orchard_quarter",
    "orchard_reflect",
    "orchard_semicircle",
    "orchard_spectrum",
)


if __name__ == "__main__":
    verify(__doc__, MODULES, ())
    print("PASS finite reflections, semicircle obstruction and regional arithmetic")
