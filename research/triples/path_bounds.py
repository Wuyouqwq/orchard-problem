"""Class capacities before the component charges. See path-bounds.md.

A is an upper bound on the size of any class. S bounds the sum of
any two different classes, even those with different steps.
The complete-pair alternative must be handled separately.
"""

from functools import cache


def check(condition, *tag):
    if not condition:
        raise ValueError(tag)


def restoration(n, u, h):
    k, r = n - u, h - u
    return u * k - k * k - 9 * u - 3 * k + 13 + r * (2 * u - 2 * r - 3 * k - 3)


@cache
def possible(n, m, u, h):
    """There may be further originals in this closed coset."""
    return any(restoration(n, a, h) <= 0 for a in range(u, min(h, m) + 1))


@cache
def consecutive(n, m):
    f = n - 4 - 2 * (n % 3 == 0)
    for x in range(m, 11, -1):
        if max(0, 3 * x - 2 * n - 2) ** 2 // 4 <= 2 * f:
            return x
        if any(possible(n, m, x, h) for h in range(x, (3 * x + 1) // 2)):
            return x
    return 0


@cache
def orbit(n, m, x):
    # Orders larger than 3*x make any second lift impossible.
    return next((h for h in range(x, 3 * x) if possible(n, m, x, h)), 3 * x)


@cache
def same(x):
    ans = [0] * (3 * x)
    for i in range(1, x - 2):
        for j in range(i + 3, x - 1):
            for k in range(j + 3, x - 1):
                ans[i + j + k] += 1
    return tuple(ans)


@cache
def rows(x):
    ans = [0] * (2 * x)
    for i in range(1, x - 2):
        for j in range(i + 3, x - 1):
            ans[i + j] += 1
    return tuple(ans)


@cache
def windows(x, y):
    ans = [0] * (2 * x + y)
    for i, a in enumerate(rows(x)):
        if a:
            for t in range(1, y - 1):
                ans[i + t] += a
    return tuple(ans)


def distinct(x, y, z):
    a, b, c = sorted((x - 2, y - 2, z - 2))
    return a * b - max(0, a + b - c) ** 2 // 4


def path_pairs(x, y, both=False):
    """First class AAB, second ABB (both) or AAB."""
    one = windows(x, y)
    two = list(windows(y, x) if both else one)
    for i in range(len(two) - 2, -1, -1):
        two[i] = max(two[i], two[i + 1])
    gap = y if both else max(x, y)
    return max(a + two[i + gap] for i, a in enumerate(one) if i + gap < len(two))


@cache
def arc(N):
    if N < 12:
        return 0
    return max(
        sum((i - k - r) % 3 == 0 for i in range(3, N - 5) for k in range(3, N - i - 2))
        for r in range(3)
    )


def rep(x):
    return max(x - 4, 0) * max(x - 5, 0) // 2


def spl(N, x):
    return max(0, (max(0, x - 2) * max(0, N - 5) + 1) // 2)


def two(s):
    return max(s - 4, 0) ** 2 // 4


@cache
def samebound(x):
    return max(same(x), default=0)


@cache
def mixed(x, y):
    return max(windows(x, y), default=0) if x >= 8 and y >= 4 else 0


@cache
def gradeunion(x, k):
    return sum(sorted(rows(x), reverse=True)[: max(0, k)])


@cache
def pathcombo(x, y):
    return max(path_pairs(x, y), path_pairs(x, y, True))


@cache
def aababc(x, y, z):
    """AAB and ABC with disjoint formal AB pair intervals."""
    part = windows(x, y)

    def chop(t):
        return max(0, t) * (max(0, t) - 1) // 2

    def prefix(t):
        h = t - 1
        return chop(h) - chop(h - x + 2) - chop(h - y + 2) + chop(h - x - y + 4)

    # At target t, 1<=k<=z-2 requires t-z+2 <= i+j <= t-1.
    abc = [prefix(t) - prefix(t - z + 2) for t in range(x + y + z + 1)]
    for i in range(len(abc) - 2, -1, -1):
        abc[i] = max(abc[i], abc[i + 1])
    return max(a + abc[t + z] for t, a in enumerate(part) if t + z < len(abc))


def across(x, y, z):
    return max(
        aababc(a, b, c)
        for a, b, c in (
            (x, y, z),
            (x, z, y),
            (y, x, z),
            (y, z, x),
            (z, x, y),
            (z, y, x),
        )
    )


@cache
def abc_pair(x, y, z):
    """Two ABC classes use different sums, separated by at least z."""
    check(4 <= x <= y <= z, x, y, z)
    sums = [0] * (x + y + z)
    for t in range(2, x + y - 3):
        count = max(0, min(x - 2, y - 2, t - 1, x + y - 3 - t))
        for w in range(1, z - 1):
            sums[t + w] += count
    best = peak = 0
    for i in range(z, len(sums)):
        peak = max(peak, sums[i - z])
        best = max(best, peak + sums[i])
    return best


def crit(n, m, S=None, F=None, include_split=True):
    if S is None:
        S = ((m - 9) ** 2 + 7) // 8 + 4
    if F is None:
        F = S // 2 + 1
    d = {}

    def add(tag, a, *data):
        d[tag] = max(d.get(tag, (0,)), (a, *data))

    def remains(tag, a, s):
        # Shared positions have to be endpoints of the old paths.
        endpoints = {"split": 2, "repeat": 2, "separate": 4, "circle": 0}.get(
            tag, 2 * len(set(tag))
        )
        if s + endpoints >= 12:
            add("foreign", a + s * (s - 1) // 6, s)

    def start(tag, a, s):
        add(tag, a)
        if a < F:
            return False
        remains(tag, a, s)
        return True

    f = n - 4 - 2 * (n % 3 == 0)
    # Treat paired circles entirely separately.
    for N in range(4, m + 1):
        cir = (
            arc(N)
            if possible(n, m, N, N)
            and (n - N) * (2 * N - n) - 3 * N + 4 + 2 * (n % 3 == 0) <= 0
            else 0
        )
        if start("circle", cir, m - N):
            add("circle+separate", cir + two(min(m - N, N + 1)), N)
        for x in range(4, min(m - N, N) + 1):
            k = n - N - x
            s = m - N - x
            closed = possible(n, m, N + x, 2 * N)
            if x >= 8 and (closed or N * (N - k - 1) <= 2 * f):
                a = rep(x)
                if closed and cir:
                    add("repeat+circle", cir + a, N, x)
                if start("repeat", a, s):
                    add(
                        "repeat+path",
                        a + max(rep(s), two(s), (x - 2) * max(0, min(s, N - x) - 2)),
                        N,
                        x,
                    )
            for y in range(4, min(x, s, N + 1 - x) + 1):
                a = (x - 2) * (y - 2)
                r = s - y
                if start("separate", a, r):
                    add(
                        "separate+path",
                        a + max(cir, rep(x), rep(r), two(r), (x - 2) * max(0, r - 2)),
                        N,
                        x,
                        y,
                    )
            if not include_split:
                continue
            if (
                N < 8
                or N * (2 * N - n - 1) > 2 * f
                or not closed
                and x * (x - k - 1) > 2 * f
            ):
                continue
            a = spl(N, x)
            if start("split", a, s):
                if min(s, N - x) >= 4:
                    add("split+split", a + spl(N, min(s, N - x)), N, x)
                if closed or s >= 4:
                    add(
                        "split+PPP",
                        a
                        + max(
                            samebound(x) if closed else 0,
                            samebound(s),
                            mixed(x, s),
                            mixed(s, x),
                            two(s),
                        ),
                        N,
                        x,
                    )
    for x in range(12, consecutive(n, m) + 1):
        a = samebound(x)
        s = m - x
        if start("AAA", a, s):
            check(x > s, n, m, "circle")
            if s >= 8:
                add("AAA+two outside", a + max(rep(s), two(s)), x)
            h = orbit(n, m, x)
            z = max(
                (
                    v + max(same(x)[i + h :], default=0)
                    for i, v in enumerate(same(x))
                    if v >= 3 and max(same(x)[i + h :], default=0) >= 3
                ),
                default=0,
            )
            add("AAA+AAA", z, x)
        if s >= 4:
            for t, v in enumerate(same(x)):
                avail = sorted(
                    (r for p, r in enumerate(rows(x)) if p < t - x + 1 or p > t),
                    reverse=True,
                )
                add("AAA+AAB", v + sum(avail[: s - 2]), x, t)
    for x in range(8, m - 3):
        for y in range(4, m - x + 1):
            s = m - x - y
            a = mixed(x, y)
            if not start("AAB", a, s):
                continue
            check(max(x, y) > s, n, m, "circle2", x, y)
            add("AAB+BBB", a + samebound(y), x, y)
            add("AAB+AAB/ABB", pathcombo(x, y), x, y)
            if s >= 4:
                add("AAB+AAC", gradeunion(x, y + s - 4), x, y)
                add("AAB+ABC", aababc(x, y, s), x, y, s)
                add(
                    "AAB+new",
                    a
                    + max(mixed(y, s), mixed(s, x), mixed(s, y), two(s), samebound(s)),
                    x,
                    y,
                    s,
                )
    for x in range(4, m // 3 + 1):
        for y in range(x, (m - x) // 2 + 1):
            for z in range(y, m - x - y + 1):
                a = distinct(x, y, z)
                s = m - x - y - z
                if not start("ABC", a, s):
                    continue
                check(z > s, n, m, "circle3", x, y, z)
                add("ABC+ABC", min((x - 2) * (y - 2), abc_pair(x, y, z)), x, y, z)
                add(
                    "ABC+ABB",
                    min(across(x, y, z), (a + (y - 2) * (z - 2)) // 2),
                    x,
                    y,
                    z,
                )
                add("ABC+AAA", a + samebound(z), x, y, z)
                if s >= 4:
                    add(
                        "ABC+ABD",
                        min((y - 2) * (z - 2), a + distinct(y, z, s)),
                        x,
                        y,
                        z,
                        s,
                    )
                    add(
                        "ABC+new",
                        a + max(mixed(z, s), mixed(s, z), samebound(s), two(s)),
                        x,
                        y,
                        z,
                        s,
                    )
    return S, F, d


def feasible(n, N):
    """Necessary inequality for complete P,Q of size N without PPP."""
    k = n - 2 * N
    f = n - 4 - 2 * (n % 3 == 0)
    return N * (N + 1) // 2 + 2 * N * k - k * (k - 1) - f <= k * (N + 8) + 2 * N


def allowed(n, m, N, x):
    """One complete oval and a single consecutive pseudoline path."""
    L = N + x
    if possible(n, m, L, 2 * N):
        return True
    k = n - L
    f = n - 4 - 2 * (n % 3 == 0)
    internal = L * (L - 1) // 2 - 3 * ((N * x - x + 1) // 2)
    M = max((N + 2) // 2, (x + 2 * N + 21) // 6)
    return internal + L * k - k * (k - 1) - f <= 3 * ((n - m) * M + (m - L) * (N // 2))


@cache
def split(n, m):
    return max(
        (
            spl(N, x)
            for N in range(8, m - 3)
            for x in range(4, min(N, m - N) + 1)
            if allowed(n, m, N, x)
        ),
        default=0,
    )


@cache
def caps(n, m, aaa=None):
    """Single-class and two-class bounds, conditional on an AAA path limit."""
    _, F, rows = crit(n, m)
    if aaa is not None:
        rows["AAA"] = (min(rows["AAA"][0], samebound(aaa)),)
    rows["split"] = (split(n, m),)
    one, two = 0, 2 * F - 2
    for label, row in rows.items():
        if "+" in label or label == "foreign":
            two = max(two, row[0])
        else:
            one = max(one, row[0])
    return one, two
