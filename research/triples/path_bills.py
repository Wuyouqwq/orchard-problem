"""Bill calculations at 75..79. See threshold-75.md and path-bounds.md.

Prices are given as P=4p. Values returned are in sixteenths. Only the
middle interval uses the two-class estimate and only at P=48.
"""

from functools import cache

from curve_bills import Charges, base, delta, require, revenue
from path_bounds import caps, feasible
import numpy as np

PRICES = (48, 51, 54, 58, 64)
BOOK = Charges(PRICES)
START, END = 75, 79


def low(n):
    return (57, 54, 57, 60, 60)[n - START]


def middle(n):
    return (60, 59, 61, 61, 63)[n - START]


def segment(n, m):
    """Upper length used for AAA. Zero means no class restriction."""
    if n == 75 and 59 <= m <= 60 or n == 76 and 57 <= m <= 59:
        return 55
    if n == 77 and 59 <= m <= 61:
        return 56
    if n == 79 and 62 <= m <= 63:
        return 57
    return 0


def domain():
    for n in range(START, END + 1):
        for m in range(low(n) + 1, middle(n) + 1):
            yield n, m, n - m


def allowance(n, m, w=0):
    return min(base.ordinary(m), n * (n - 1) - 3 * m * (n - m) + n - 4 - delta(n) - w)


def pair(n, m):
    h = (n + 3) // 2
    N, k = m // 2, n - m
    if m % 2 or N < 8 or (N - k) * (k - 1) > n - 4 - delta(n):
        return BOOK.zero
    if m <= h:
        return BOOK.pair(N) + BOOK.circle(N)
    return BOOK.pair(N) if feasible(n, N) else BOOK.zero


@cache
def amount(n, m, U):
    if m < 12:
        return BOOK.zero
    require(0 <= U <= base.ordinary(m))
    return np.maximum(pair(n, m), BOOK.nonpair(m, min(m, (n + 3) // 2))[U // 6])


@cache
def net(n, m):
    return np.array([revenue(n, p) for p in PRICES], dtype=np.int64) - amount(
        n, m, allowance(n, m)
    )


@cache
def secondary(m):
    # Take the larger circle range and allow every complete pair satisfying
    # the original exterior-pair test. This is enough in the lower range.
    return tuple(
        map(
            int,
            np.maximum.reduce(
                [BOOK.at_limit(n, m) for n in range(START, END + 1) if m <= low(n)]
            ),
        )
    )


def class_bill(r, L, A, S, limit=None):
    """Maximum profit of the classes subject to two size restrictions.

    r[v] lower-bounds the number of labels at size v for both partitions.
    A piece limit, when present, uses original units before scaling.
    """
    require(len(r) == L + 1 and r.dtype == np.int64)
    r = r.copy()
    r[:8] = base.INF
    r[A + 1 :] = base.INF
    v = np.arange(L + 1, dtype=np.int64)
    weight = v + r + 3
    fee = 4 * 48 * (np.maximum(9, r) - 9) + 672
    if limit is not None:
        fee = np.maximum(fee, 96 * v - 16 * limit)
    profit = 96 * v - base.closure(np.minimum(base.INF, fee))
    best = max(0, int(profit[weight <= L].max(initial=0)))
    # After processing all sizes through x, small[t] is the best
    # profit using only these sizes and spending at most t triples.
    small = np.zeros(L + 1, dtype=np.int64)
    for x in range(8, min(S // 2, L) + 1):
        w = int(weight[x])
        if profit[x] > 0:
            copies = 1
            while copies * w <= L:
                d = copies * w
                small[d:] = np.maximum(small[d:], small[:-d] + copies * profit[x])
                copies *= 2
        # If a largest class y exceeds S/2, all others are <= S-y.
        y = S - x
        if S < 2 * y and y <= min(A, L) and weight[y] <= L:
            best = max(best, int(small[L - weight[y]] + profit[y]))
    return max(best, int(small[L]))


def charges(n, m, L, A, S, limit=None):
    r = base.lower(base.envelope(m, min(m, (n + 3) // 2)), L)
    return max(class_bill(r, L, A, S, limit), int(pair(n, m)[0]))


def primary(n, m, w):
    length = segment(n, m)
    U = allowance(n, m, w)
    if not length:
        return (0, 0, 0, int(amount(n, m, U)[0]))
    A, S = caps(n, m, length)
    return (length, A, S, charges(n, m, U // 6, A, S))


def tariff(n, m, d=22, base_fee=96, slope=144, quotes=None):
    """Upper bill for all positive secondary curves together.

    Use the tangent at an integer on each side of the primary cubic.
    Retain the single-curve alternative. A feasible family of 32
    contributing rows is rejected even if further rows are present.
    """
    k = n - m
    if quotes is None:
        quotes = {a: int(amount(n, a, base.ordinary(a))[0]) for a in range(12, k + 10)}
    require(all(v <= 0 or a >= d for a, v in quotes.items()))
    cap = max([0] + list(quotes.values()))
    if k + 27 >= 2 * d:
        for a in range(d, k + 28 - d):
            require(quotes[a] <= base_fee + slope * (a - d), n, m, a)
        for q in range(2, 33):
            u, v = 9 * q // m, (d - 9) * q // k
            require(u <= v and v > 0)
            D = (
                9 * q * (q - 1)
                + m * u * (u + 1)
                + k * v * (v + 1)
                - 18 * q * u
                - 2 * v * (d - 9) * q
            )
            if D >= 0:
                require(q < 32)
                cap = max(cap, q * base_fee + slope * (D // (2 * v)))
    return cap
