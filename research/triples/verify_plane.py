"""Prove the cubic intersection bounds and their incidence consequences from source."""
from verify_modules import verify

MODULES = (
    "orchard_polyline",
    "orchard_poly_arith",
    "orchard_nine_bound",
    "orchard_cubic_line",
    "orchard_shear",
    "orchard_eight",
    "orchard_losses",
    "orchard_weights",
    "orchard_incidence",
    "orchard_plane_matrix",
    "orchard_pencil",
    "orchard_grid",
    "orchard_smooth",
)


if __name__ == "__main__":
    verify(__doc__, MODULES, ("check_plane.py",))
    print("PASS affine cubic geometry and incidence certificates")
