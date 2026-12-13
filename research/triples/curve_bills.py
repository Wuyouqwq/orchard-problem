"""Largest possible signed amount on a single cubic. See threshold-80.md.

P is four times the price. All amounts are in sixteenths, with the
lower bound rounded down once, after applying the defect estimate.
"""

from fractions import Fraction
from functools import cache
from math import lcm

import fan_bills as base
import polyfan_peak
from polyfan_curve import RATES
from fan_bills import delta, require, INF
import numpy as np

PRICES = (48, 54, 64, 72)


@cache
def coefficients(p):
    if p == 48:
        x, e = polyfan_peak.X_PRICE, polyfan_peak.E_PRICE
    else:
        x, e = next((Fraction(x), Fraction(e)) for a, x, e in RATES if a == p)
    den = lcm((16 * x).denominator, (16 * e).denominator)
    return den, int(den * 16 * x), int(den * 16 * e)


def revenue(n, p):
    den, x, e = coefficients(p)
    require(den > 0 and e >= 0 and 32 * den + x + 4 * e > 0)
    f = n - 4 - delta(n)
    return (16 * n * (n - 1) * den - (32 * den + x + 4 * e) * f + 12 * e) // den


class Charges:
    def __init__(self, prices=PRICES):
        require(prices and all(44 <= p <= 96 for p in prices))
        self.prices = prices
        self.P = np.array(prices, dtype=np.int64)
        self.zero = np.zeros(len(prices), dtype=np.int64)

    def prefixes(self, labels, expanded):
        # Only components with at least eight retained vertices are used.
        # Each nonempty class contains at least one such component.
        require(labels.dtype == np.int64 and len(labels) < 4000)
        j = np.maximum(labels, 9)
        j[:8] = INF
        fees = np.minimum(INF, 4 * self.P * (j[:, None] - 9) + 672)
        costs = base.closure(fees)
        v = np.arange(len(j), dtype=np.int64)
        needed = v + base.closure(j) + 3 if expanded else v
        mask = needed < len(j)
        result = np.zeros_like(costs)
        np.maximum.at(result, needed[mask], (96 * v[:, None] - costs)[mask])
        return np.maximum.accumulate(result, axis=0)

    @cache
    def pair(self, N):
        profile = base.pair_profile(N)
        j = 9
        r = np.full(1 + N * (N - 5) // 2, INF, dtype=np.int64)
        for v in range(8, len(r)):
            while profile[j] < 6 * v:
                j += 1
            r[v] = j
        return self.prefixes(r, False)[-1]

    @cache
    def circle(self, N):
        if N < 12:
            return self.zero
        e = base.tab()[N, "circle"]
        return self.prefixes(base.lower(e, e[0] // 6), False)[-1]

    @cache
    def nonpair(self, m, h):
        e = base.envelope(m, h)
        return self.prefixes(base.lower(e, base.ordinary(m) // 6), True)

    def at_limit(self, n, m, U=None):
        if m < 12:
            return self.zero
        if U is None:
            U = base.ordinary(m)
        require(0 <= U <= base.ordinary(m))
        h = (n + 3) // 2
        main = self.nonpair(m, min(m, h))[U // 6]
        N, k = m // 2, n - m
        if m % 2 or N < 8 or (N - k) * (k - 1) > n - 4 - delta(n):
            return main
        pair = self.pair(N)
        if m <= h:
            pair = pair + self.circle(N)
        return np.maximum(main, pair)
