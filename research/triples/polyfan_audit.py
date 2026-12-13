"""Integer-polynomial audit of the three local exclusions in polyfan.md.

The input to each calculation is a formal set of coordinates. No point
configurations or arrangements are searched. Cross products here use
the full homogeneous representatives, including their common factors.
"""
from check_pentagon import cross, meet, variables


def equal(name, a, b):
    if isinstance(a, tuple):
        for i, (x, y) in enumerate(zip(a, b, strict=True)):
            equal(f"{name}[{i}]", x, y)
    elif a-b:
        raise ArithmeticError(name)


def times(k, point):
    return tuple(k*x for x in point)


def polygon():
    s, t, a, b, h, d, e = variables(7)
    W, Y, V = (1, 0, 0), (0, 1, 0), (a, b, -h)
    D, E = (d, -b, h), (-a, e, h)
    for base, endpoint in ((W, D), (Y, E)):
        equal("opposite-ray support", sum(x*y for x, y in
              zip(cross(base, V), endpoint, strict=True)), 0)
    sl, sr = s*d-b*t-h, t*e-a*s-h
    equal("separation", s*t*cross(D, E)[2],
          sl*sr + (b*t+h)*sr + (a*s+h)*sl + h*(b*t+a*s+h))


def cold():
    x, y, z, p, q, _, _ = variables(7)
    V, a, w, c = (0, 0, 1), (1, 0, 1), (1, 1, 1), (0, 1, 1)
    X, X1 = (1+x, 1, 1), (1, 1+y, 1)
    R, L, M = meet(a, X, V, c), meet(c, X1, V, a), (-1, -1, z)
    equal("R", R, (0, -1, x))
    equal("L", L, (1, 0, -y))
    equal("first diagonal", meet(X, a, V, w), (1, 1, 1-x))
    equal("second diagonal", meet(X1, c, V, w), (-1, -1, y-1))
    T, T1 = meet(R, M, a, w), meet(L, M, c, w)
    equal("horizontal height", T, (-x, 1+z-x, -x))
    equal("vertical intercept", T1, (1+z-y, -y, -y))
    H = meet(X1, c, T1, (0, 1, 0))
    equal("vertical height", H, (y-z-1, y*(y-z), y))
    equal("strict order", q-p-(y-x),
          (q-y+z) - (p*x-x+z+1) - ((1-x)*p-1))


def fan(a, c, r, l, m, w, pivot):
    t = meet(r, m, a, w)
    q = meet(a, r, l, m)
    origin = (0, 0, 1)
    s = meet(t, pivot, origin, c)
    return t, q, s, meet(q, s, origin, m)


def hot():
    x, y, z, u, v, _, _ = variables(7)
    a, w, c = (1, 0, 1), (1, 1, 1), (0, 1, 1)
    r, l, m = (0, -1, x), (-1, 0, y), (-1, -1, z)
    t, q, s, n = fan(a, c, r, l, m, w, (1, 0, u))
    t1, q1, s1, n1 = fan(c, a, l, r, m, w, (0, 1, v))
    equal("T", t, (-x, 1+z-x, -x))
    equal("Q", q, (z-x-y, -1-y, x*y-y+z))
    equal("S", s, (0, 1+z-x, x*(u-1)))
    equal("reflected T", t1, (y-z-1, y, y))
    equal("reflected Q", q1, (1+x, x+y-z, x-x*y-z))
    equal("reflected S", s1, (1+z-y, 0, y*(v-1)))
    equal("N", n, times(1+z-x, (z-x-y, z-x-y, u*x+x*y-x-y+z)))
    equal("reflected N", n1, times(1+z-y, (z-x-y, z-x-y, v*y+x*y-x-y+z)))
    residual = (x-z-1)*(y-z-1)*(x+y-z)*(u*x-v*y)
    equal("synchronization", cross(n, n1), (residual, -residual, 0))


if __name__ == "__main__":
    polygon()
    cold()
    hot()
    print("PASS polygon separation, two height comparisons and synchronized intersections")
