"""Polynomial identities used at the ordinary corner in polyfan_peak.md.

This checks only homogeneous substitutions and factorizations.
The incidence and real-order hypotheses are geometric inputs.
"""
from check_pentagon import incidence, variables


def zero(value):
    if value:
        raise ArithmeticError(value.z)


def main():
    a, b, c, d, s, u, v, x, z, lam, mu = variables(11)
    F, W, X, Z = (0, 0, 1), (1, 0, 1), (1, 1, 1), (0, 1, 1)
    A, B = (1 + a, 1, 1), (1, 1 + b, 1)
    P, Q = (s, -1, s + a), (-s, 1, 1 + b * s)
    C, D = (0, -c, 1), (-d, 0, 1)
    U, U1 = (1, -u, 1), (-v, 1, 1)
    t = a * b
    h, k = a + t, b + t
    V1, V2, V3 = (b + h, 0, b), (1 + a, 1 + b, 1 - t), (0, a + k, a)
    TA = (b * u + h * (1 + u), b * u, b * u)
    TB = (a * v, a * v + k * (1 + v), a * v)
    for triangle in (
        (W, A, P), (Z, B, Q), (P, F, Q),
        (A, B, V1), (F, W, V1), (A, B, V3), (F, Z, V3),
        (W, A, V2), (Z, B, V2), (U, V1, TA), (U1, V3, TB),
        (X, A, TA), (X, B, TB),
    ):
        zero(incidence(*triangle))
    zero(incidence(C, U, P) - (a * c + s * u - 1))
    zero(incidence(D, U1, Q) - (s - v - b * d * s))
    # Both denominators in (2) are positive.
    denominator = (1 + u) * (1 + v)
    eq2 = (t - 1) * denominator + b * u * (1 + v) + a * v * (1 + u)
    zero(incidence(TA, V2, TB) - h * k * eq2)
    L = (x, z + b * x, z)
    zero(incidence(B, Z, L))
    zero(incidence(U, V1, L) + b * (u - h) * x - (h + u * (b + h)) * z)
    zero(lam * (x - z) + mu * (L[1] - z) - z - (lam + b * mu) * x + (1 + lam) * z)
    upper = (t - 1) * denominator + (v - t) * u * (1 + v) + (u - t) * v * (1 + u)
    zero(upper + (1 - u * v) * (1 + u + v - t))
    print("PASS ordinary-corner incidence identities and upper bound")


if __name__ == "__main__":
    main()
