"""Exact independent checks for the two exterior-pencil estimates.

The symbolic calculation uses all three rational cubic models. It
checks the determinant, translation and resultant identities only.
The complex intersection argument and real order are in the note.
"""

from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import comb


def check(test, *args):
    if not test:
        raise ArithmeticError(args)


# Sparse polynomials over Z in a, b, c, x, y, w, u, v.
def var(i):
    return {tuple(int(i == j) for j in range(8)): 1}


def plus(*terms):
    z = Counter()
    for p in terms:
        z.update(p)
    return {u: n for u, n in z.items() if n}


def neg(p):
    return {u: -n for u, n in p.items()}


def times(*terms):
    p = {(0,) * 8: 1}
    for q in terms:
        z = Counter()
        for e, a in p.items():
            for f, b in q.items():
                z[tuple(i + j for i, j in zip(e, f))] += a * b
        p = {u: n for u, n in z.items() if n}
    return p


def coefficients(p):
    return [
        {(e[0], 0, *e[2:]): value for e, value in p.items() if e[1] == j}
        for j in (2, 1, 0)
    ]


def determinant(M):
    def term(p):
        n = sum(i > j for k, i in enumerate(p) for j in p[k + 1 :])
        v = times(*(M[i][j] for i, j in enumerate(p)))
        return neg(v) if n % 2 else v

    return plus(*(term(p) for p in permutations(range(len(M)))))


def check_rational():
    a, b, c, x, y, w, u, v = map(var, range(8))
    one = times()
    A, B = plus(times(a, a), c), plus(times(b, b), c)
    f = plus(
        times(w, A, B),
        neg(times(x, plus(times(a, a), times(a, b), times(b, b), c))),
        times(y, plus(a, b)),
    )
    det = determinant([[A, times(a, A), one], [B, times(b, B), one], [x, y, w]])
    check(det == times(plus(b, neg(a)), f))
    # Replace a and b by independent translates, clearing the two
    # squared denominators. Both maps fix the preimages of the node.
    s, S = plus(times(u, a), neg(c)), plus(u, a)
    t, T = plus(times(v, b), neg(c)), plus(v, b)
    check(plus(times(s, s), times(c, S, S)) == times(A, plus(times(u, u), c)))
    check(plus(times(t, t), times(c, T, T)) == times(B, plus(times(v, v), c)))
    g = plus(
        times(w, A, B, plus(times(u, u), c), plus(times(v, v), c)),
        neg(
            times(
                x,
                plus(
                    times(s, s, T, T),
                    times(s, S, t, T),
                    times(t, t, S, S),
                    times(c, S, S, T, T),
                ),
            )
        ),
        times(y, S, T, plus(times(s, T), times(t, S))),
    )
    check(max(e[1] for e in g) == 2)
    # Eliminate b with the four-row Sylvester determinant.
    r, j, k = coefficients(f)
    z, l, m = coefficients(g)
    resultant = determinant(
        [[r, j, k, {}], [{}, r, j, k], [z, l, m, {}], [{}, z, l, m]]
    )
    check(max(e[0] for e in resultant) == 8)
    # Exact monic division by a²+c works with c still a variable.
    # The double root at c=0 checks the cusp multiplicity too.
    q = {}
    left = resultant
    for i in range(8, 1, -1):
        top = {(i - 2, *e[1:]): n for e, n in left.items() if e[0] == i}
        q = plus(q, top)
        left = plus(left, neg(times(A, top)))
    check(not left and resultant == times(q, A))
    check(max(e[0] for e in q) == 6)
    print(
        "Rational residual polynomial, resultant terms",
        len(resultant),
        "quotient terms",
        len(q),
        "degree 6",
    )


def check_bins():
    for t in range(2, 201):
        bins = sum(3 * (i - 1) * (t - i) for i in range(2, t))
        check(bins == 3 * comb(t, 3), t)
        for r in range(4):
            check((2 * t - 1) * r <= 6 * t - 3, t, r)
    print("Gap sums and endpoint terms through t = 200")


def check_grid():
    cases = 0
    for u in range(63, 501):
        marks = (u - 3) // 4
        h = 5 * u // 4
        check((h + 45) // 8 <= marks, u, h)
        for k in range(2, u // 2 + 1):
            needed = k * (u - k + 1) - (u + k - 4)
            check(2 * k * marks < needed, u, k)
            cases += 1
    print("Closed grid cut comparisons", cases)
    for n, u, t, h, z, total in (
        (96, 64, 4, 82, 15, 482),
        (120, 80, 4, 114, 19, 762),
        (150, 100, 5, 162, 24, 1202),
        (179, 120, 5, 212, 29, 1742),
    ):
        k = n - u
        check(2 <= k <= u // 2 and 3 * t <= u <= h)
        # Each unit of each cheap bin can save t-j.
        saving = sum(3 * (j - 1) * (t - j) for j in range(2, t))

        def upper(width):
            return max(r + ((width - r) // 2 + saving) // t for r in range(4))

        check(z == (u - 3) // 4 == upper(h) < upper(h + 1))
        check(total == (k * (u - k + 1) - (n - 4) + 1) // 2 and total > k * z)
        print(
            "n, u, h, marks per outsider, required, available", n, u, h, z, total, k * z
        )


def check_irregular():
    # Independent of ratios on any real cubic, compare exact fractions.
    for m, k, t in ((10000, 3545, 22), (125000, 63710, 51), (8000000, 5742756, 201)):
        d = m - k - 1
        charge = k * m * m * (24 + Fraction(4 * m, t) + 2 * (t - 1) * (t - 2))
        allowance = charge + 4 * (m - 1) * k * (m + k - 4)
        must = max(
            d * d * ((k - 1) * d + 3), Fraction(3 * (k - 1) * (m - 2) * d * d, 8)
        )
        check(allowance < must, m, k, t)
    print("Irregular cubic comparisons", 3)


if __name__ == "__main__":
    check_rational()
    check_bins()
    check_grid()
    check_irregular()
