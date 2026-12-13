"""Independent class check using direct rank frequencies and root counts.

This asks whether any allowed class or pair exceeds the two given caps.
It reads no production functions or data. See path-bounds.md.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product


ROWS = {
    75: (59, 55, ((288, 316), (288, 330))),
    76: (57, 55, ((288, 292), (288, 304), (288, 316))),
    77: (59, 56, ((300, 316), (300, 330), (300, 342))),
    79: (62, 57, ((313, 356), (319, 368))),
}


def check(condition, *args):
    if not condition:
        raise ArithmeticError(args)


@cache
def layers(x):
    T = Counter(
        i + j + k
        for i, j, k in combinations(range(1, x - 1), 3)
        if j - i >= 3 and k - j >= 3
    )
    D = Counter(i + j for i, j in combinations(range(1, x - 1), 2) if j - i >= 3)
    return T, D


@cache
def cross(x, y):
    return Counter(i + j for i, j in product(range(1, x - 1), range(1, y - 1)))


@cache
def windows(x, y, z=0):
    row = layers(x)[1] if z == 0 else cross(x, y)
    L = y if z == 0 else z
    out = Counter()
    for i, v in row.items():
        for k in range(1, L - 1):
            out[i + k] += v
    return out


def top(row, count=1):
    if count == 1:
        return max(row.values(), default=0)
    return sum(sorted(row.values(), reverse=True)[:count])


def apart(U, V, a, b):
    """Disjoint formal intervals of lengths a,b. Also used at a=b for gaps."""
    return max(
        (v + w for i, v in U.items() for k, w in V.items() if i - k >= a or k - i >= b),
        default=0,
    )


@cache
def nominal(order):
    residues = Counter(
        (a - c) % 3 for a in range(3, order) for c in range(3, order - a - 2)
    )
    return top(residues) if order >= 12 else 0


def repeat(x):
    return sum(layers(x)[1].values()) if x >= 8 else 0


def separate(x):
    return max(((i - 2) * (x - i - 2) for i in range(4, x - 3)), default=0)


def split(N, x):
    return ((N - 5) * (x - 2) + 1) // 2 if x >= 4 and N >= 8 else 0


@cache
def outside(N, x):
    best = 0
    for d in range(3):
        for q in range(d, min(N - x + d, (N + d) // 2) + 1):
            for p in range((x - d) // 2 + 1):
                if not p or q == d:
                    best = max(best, p + q)
                    continue
                for arcs in (1, 2):
                    if (
                        3 * p + q <= N + 6 + arcs
                        and 3 * p + d <= x + 6 + arcs
                        and 3 * p + 6 * q <= 2 * N + 15 - arcs + d
                    ):
                        best = max(best, p + q)
    check(best <= max((N + 2) // 2, (x + 2 * N + 21) // 6), N, x, best)
    return best


def verify(n, m, length, single, pair):
    f = n - 4 - 2 * (n % 3 == 0)

    def closed(L, H):
        return any(
            -9 * a * a
            + (9 * H + 6 * n - 3) * a
            - 2 * H * H
            - 3 * (n + 1) * H
            - n * n
            - 3 * n
            + 13
            <= 0
            for a in range(L, min(H, m) + 1)
        )

    def large(V, s, paths):
        check(V <= single, n, m, "one", V)
        if 2 * V <= pair:
            return False
        if s + 2 * paths >= 12:
            check(V + s * (s - 1) // 6 <= pair, n, m, "other step", V, s)
        return True

    for N in range(4, m + 1):
        H = nominal(N) if (n - N) * (2 * N - n) <= 3 * N + f - n else 0
        if large(H, m - N, 0):
            check(H + separate(min(N + 1, m - N)) <= pair, n, m, N, "circle")
        for x in range(4, min(N, m - N) + 1):
            L = N + x
            s, k = m - L, n - L
            same = closed(L, 2 * N)
            if same or N * (N - k - 1) <= 2 * f:
                u = repeat(x)
                if same:
                    check(H + u <= pair, n, m, N, x, "circle repeat")
                if large(u, s, 1):
                    extra = max(
                        repeat(s), separate(s), (x - 2) * max(0, min(s, N - x) - 2)
                    )
                    check(u + extra <= pair, n, m, N, x, "repeat")
            for y in range(4, min(x, s, N + 1 - x) + 1):
                w = (x - 2) * (y - 2)
                t = s - y
                if large(w, t, 2):
                    extra = max(H, repeat(x), repeat(t), separate(t), (x - 2) * (t - 2))
                    check(w + extra <= pair, n, m, N, x, y, "separate")
            if N < 8:
                continue
            if not same:
                tau = min(sum((2 * i + j) % N < x for i in range(N)) for j in (0, 1))
                U = x * (x - 1) // 2
                V = (N * (N - 1 - x) + tau) // 2
                need = U + V + tau + L * k - k * (k - 1) - f
                if need > 3 * ((n - m) * outside(N, x) + s * (N // 2)):
                    continue
            w = split(N, x)
            if large(w, s, 1):
                extra = max(
                    split(N, min(s, N - x)),
                    top(layers(x)[0]) if same else 0,
                    top(layers(s)[0]),
                    top(windows(s, x)),
                    top(windows(x, s)),
                    separate(s),
                )
                check(w + extra <= pair, n, m, N, x, "split", w, extra)

    for x in range(12, length + 1):
        T = layers(x)[0]
        s = m - x
        if large(top(T), s, 1):
            check(s < x and top(T) + repeat(s) <= pair, n, m, x, "AAA")
            gap = next((h for h in range(x, 3 * x) if closed(x, h)), 3 * x)
            check(apart(T, T, gap, gap) <= pair, n, m, x, "AAA AAA")
        if s >= 4:
            check(apart(T, windows(x, s), x, s) <= pair, n, m, x, "AAA AAB")

    for x in range(8, m - 3):
        for y in range(4, m - x + 1):
            s = m - x - y
            U = windows(x, y)
            v = top(U)
            if not large(v, s, 2):
                continue
            check(max(x, y) > s, n, m, x, y)
            w = max(
                v + top(layers(y)[0]),
                apart(U, U, max(x, y), max(x, y)),
                apart(U, windows(y, x), x, y),
            )
            if s >= 4:
                w = max(
                    w,
                    top(layers(x)[1], y + s - 4),
                    apart(U, windows(x, y, s), x, s),
                    v
                    + max(
                        top(windows(y, s)),
                        top(windows(s, x)),
                        top(windows(s, y)),
                        separate(s),
                        top(layers(s)[0]),
                    ),
                )
            check(w <= pair, n, m, x, y, "AAB", w)

    for x in range(4, m // 3 + 1):
        for y in range(x, (m - x) // 2 + 1):
            for z in range(y, m - x - y + 1):
                s = m - x - y - z
                v = top(cross(x, y), z - 2)
                if not large(v, s, 3):
                    continue
                check(s < z, n, m, x, y, z)
                w = max((x - 2) * (y - 2), v + top(layers(z)[0]))
                for a, b, c in permutations((x, y, z)):
                    if a >= 8:
                        w = max(w, apart(windows(a, b), windows(a, b, c), a, c))
                    if s >= 4:
                        w = max(w, top(cross(a, b), c + s - 4))
                if s >= 4:
                    w = max(
                        w,
                        v
                        + max(
                            top(windows(z, s)),
                            top(windows(s, z)),
                            top(layers(s)[0]),
                            separate(s),
                        ),
                    )
                check(w <= pair, n, m, x, y, z, "ABC", w)


def complete(n, N):
    k = n - 2 * N
    best = max(
        3 * (p + d) - 2 * d
        for d in range(3)
        for p in range(N + 1)
        if 3 * p + d <= N + 8
    )
    need = N * (N - 1) // 2 + N + 2 * N * k - k * (k - 1) - (n - 4 - 2 * (n % 3 == 0))
    check(k * best + 2 * N < need, n, N)


if __name__ == "__main__":
    count = 0
    for n, (start, bound, targets) in ROWS.items():
        for m, (A, S) in enumerate(targets, start):
            verify(n, m, bound, A, S)
            count += 1
    complete(76, 26)
    print("PASS independent class audit in", count, "rows, plus a complete pair")
