"""Labels for pieces of triangular meshes on one integral cubic.

See fan-labels.md for the geometric input, including the lift for two circles.
The single-circle and noncircular label prices are in fan_labels_costs0.csv.
"""
from functools import cache


def circle(n, residue):
    for a in range(3, n-5):
        for b in range(3, n-2-a):
            c = n-a-b
            if (a-c-residue) % 3 == 0:
                yield 6, a-c, b-a, c-b


def split(n, length, parity):
    for i in range(1, length-1):
        for d in range(3, n-2):
            if (i+d-parity) % 2 == 0:
                yield 6, i, i+d, i+n-d


def repeat(length):
    for i in range(1, length-1):
        for j in range(i+3, length-1):
            yield 6, i+j, i, j


def separate(x, y):
    for i in range(1, x-1):
        for j in range(1, y-1):
            yield 6, i+j, i, j


def rank(n, sigma):
    for i in range(1, n-1):
        for j in range(i+3, min(n-1, (sigma-i-3)//2+1)):
            k = sigma-i-j
            if j+3 <= k <= n-2:
                yield 6, i, j, k


def slices(n, j, c):
    """Integer height count in a strip 3 <= r-q <= n-3."""
    s = j-c
    width = n-5
    full = min(width//2, s//2)
    flat = min(full, max(0, (s-c+1)//2))
    value = flat*c + (full-flat)*(s-flat-full)
    if width % 2:
        value += (max(0, min(c, s-width))+1)//2
    return value


@cache
def pair_profile(n, t=0, legacy=False):
    """Six times the vertex bound at each j, constant from 4*n on."""
    if n < 8 or t != 0 or legacy:
        raise ValueError((n, t, legacy))
    out = [0]*(4*n+1)
    ceiling = n*(n-5)//2
    for j in range(6, 4*n):
        out[j] = 6*min(ceiling, max(slices(n, j, c) for c in range(2, j-3)))
    out[4*n] = 6*ceiling
    return tuple(out)
