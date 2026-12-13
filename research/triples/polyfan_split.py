"""Exact high-line budget for reducible triangle components in polyfan_split.md."""

from fractions import Fraction
from math import comb, isqrt

# p, 4X, 4E, 4A
RATES = ((11, -47, 92, 122), (12, -54, 96, 132),
         (18, -108, 138, 192), (24, -150, 180, 252))


def audit():
    count, worst = 0, None
    for p, x, e, a in RATES:
        for r in range(4, 20):
            cap = r * (179 - r) // 2
            gain = (x + 4 * e) * comb(r, 2) + 4 * e * (r - 3) - 2 * r * a
            for v in range(3, cap + 1):
                j = max(6 + (v > 3), isqrt(8 * v - 1) + 1, 2 + (2 * v + r - 3) // (r - 2))
                need = max(0, 6 * v - p * j + 6 * p - 18)
                slack = gain * v - 4 * cap * need
                if slack <= 0:
                    raise ArithmeticError(p, r, v, j, slack)
                result = Fraction(slack, 4 * v), p, r, v
                worst = result if worst is None else min(worst, result)
                count += 1
    print("PASS reducible", count, "inequalities, min margin and (p,r,v)", *worst)


if __name__ == "__main__":
    audit()
