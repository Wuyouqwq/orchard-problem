"""Upper envelopes for the short triangles, at a fixed pure-line budget.

Units of money are sixteenths. Price P means p=P/4. All table entries
and both min-plus closures use integers. See threshold-120.md.
"""

from functools import cache
import csv
import math
from pathlib import Path
import os

for key in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
    "OMP_NUM_THREADS",
):
    os.environ[key] = "1"

import numpy as np
from fan_labels import pair_profile
from fan_labels_costs import P as KNOTS
from fan_local import require

ROOT = Path(__file__).resolve().parent
PRICES = (
    44,
    45,
    46,
    47,
    48,
    49,
    50,
    51,
    52,
    54,
    56,
    58,
    60,
    62,
    64,
    66,
    68,
    70,
    72,
    74,
    76,
    78,
    80,
    82,
    84,
    86,
    88,
    90,
    92,
    94,
    96,
)
INF = 10_000_000
MONEYS = np.array(PRICES, dtype=np.int64)
CIRCLES = ((121, 67), (125, 69), (140, 76), (150, 81), (179, 96))


def delta(n):
    return 2 if n % 3 == 0 else 0


def last(n):
    return (4 * n + 13) // 5


def circle_cap(n):
    return next(limit for stop, limit in CIRCLES if n <= stop)


def ordinary(a):
    return a * (a - 3) + 6 if a >= 17 else a * (a - 1)


def revenue(n, p):
    f = n - 4 - delta(n)
    x = 120 - 7 * p if p <= 48 else 216 - 9 * p if p <= 72 else 72 - 7 * p
    e = 192 + 4 * p if p <= 48 else 48 + 7 * p
    return 16 * n * (n - 1) - (32 + x + 4 * e) * f + 12 * e


def scores(n):
    return np.array([revenue(n, p) for p in PRICES], dtype=np.int64)


@cache
def deep():
    with (ROOT / "deep_cut_base.csv").open(encoding="ascii") as f:
        return {
            (int(row["n"]), int(row["m"])): int(row["w"]) for row in csv.DictReader(f)
        }


def pure(n, m):
    return min(
        ordinary(m), n * n - 3 * m * (n - m) - 4 - delta(n) - deep().get((n, m), 0)
    )


@cache
def tab():
    out = {}
    with (ROOT / "fan_labels_costs0.csv").open(encoding="ascii") as f:
        for row in csv.DictReader(f):
            out[int(row["m"]), row["kind"]] = tuple(int(row[str(k)]) for k in KNOTS)
    return out


def envelope(m, h):
    return tuple(
        map(
            max,
            zip(
                tab()[min(m, h), "circle"],
                *(tab()[m, kind] for kind in ("rank", "repeat", "separate", "split")),
            ),
        )
    )


def lower(e, c):
    v = np.arange(c + 1, dtype=np.int64)
    # j^2 >= 12v-3
    d = np.array(
        [math.isqrt(max(0, 12 * i - 4)) + 1 for i in range(c + 1)], dtype=np.int64
    )
    for k, b in zip(KNOTS[1:], e[1:]):
        d = np.maximum(d, (6 * v - b + k - 1) // k)
    d[(6 * v > e[0]) | (v < 3)] = INF
    return d


def closure(d):
    # For a sum v examine the smaller of the last two sub-sums.
    # Unlike a single pass over the available part sizes, this handles repeats.
    b = d.copy()
    b[0] = 0
    for v in range(6, len(d)):
        k = v // 2
        b[v] = np.minimum(b[v], (b[3 : k + 1] + b[v - 3 : v - k - 1 : -1]).min(axis=0))
    return b


def prefixes(r, expanded=True):
    # Maximise 96*v - 4P*j + (24P-288) per component.
    # Reserve 3 further triples once for a nonempty expansion.
    # r can be INF. Before saturation, 4*96*INF exceeds signed 32 bits.
    require(r.dtype == np.int64 and len(r) < 4000 and r.min() >= 6 and r.max() <= INF)
    fees = np.minimum(INF, 4 * MONEYS * (r[:, None] - 6) + 288)
    costs = closure(fees)
    v = np.arange(len(r), dtype=np.int64)
    if expanded:
        count = v + closure(r) + 3
    else:
        count = v
    cap = len(r) - 1
    mask = count <= cap
    result = np.zeros_like(costs)
    np.maximum.at(result, count[mask], (96 * v[:, None] - costs)[mask])
    return np.maximum.accumulate(result, axis=0)


@cache
def pair(N):
    # Here every original in the two real components belongs to one
    # of the two complete grids. No expansion is used for PQQ.
    w = pair_profile(N)
    r = np.full(1 + N * (N - 5) // 2, INF, dtype=np.int64)
    j = 6
    for i in range(3, len(r)):
        while w[j] < 6 * i:
            j += 1
        r[i] = j
    return prefixes(r, False)[-1]


@cache
def other(N):
    # PPP when the complete pair also permits a triple on P alone.
    if N < 12:
        return np.zeros(len(PRICES), dtype=np.int64)
    e = tab()[N, "circle"]
    return prefixes(lower(e, e[0] // 6), False)[-1]


@cache
def nonpair(m, h):
    return prefixes(lower(envelope(m, h), ordinary(m) // 6))


def value(n, m, U=None):
    return at_limit(n, m, circle_cap(n), U)


def at_limit(n, m, h, U=None):
    if m < 12:
        return np.zeros(len(PRICES), dtype=np.int64)
    if U is None:
        U = ordinary(m)
    z = nonpair(m, min(m, h))[U // 6]
    if m >= 16 and m % 2 == 0:
        N = m // 2
        k = n - m
        if (N - k) * (k - 1) <= n - 4 - delta(n):
            cp = pair(N)
            if m <= h:
                cp = cp + other(N)
            z = np.maximum(z, cp)
    return z


def all_values(n):
    return np.stack([value(n, m) for m in range(last(n) + 1)], axis=1)


def test_raw():
    for n in range(120, 180):
        require(last(n) < 148 and 44 <= min(PRICES) <= max(PRICES) <= 96)
        for a in range(circle_cap(n) + 1, last(n) + 1):
            ell = n - a
            require(a * ell - ell * ell - 9 * a - 3 * ell + 13 > 0, n, a)
        for m in range(12, last(n) + 1):
            require(pure(n, m) >= 0, n, m)
