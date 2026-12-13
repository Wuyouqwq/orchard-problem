"""Exact intersections over Q, including a grid and a singular base point."""
from fractions import Fraction as Q
from math import comb, prod


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def rank(rows):
    rows = [list(map(Q, row)) for row in rows]
    r = 0
    for col in range(len(rows[0])):
        k = next((i for i in range(r, len(rows)) if rows[i][col]), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        rows[r] = [q / rows[r][col] for q in rows[r]]
        for i in range(r + 1, len(rows)):
            if rows[i][col]:
                rows[i] = [q - rows[i][col] * a for q, a in zip(rows[i], rows[r])]
        r += 1
    return r


def monomials(x, y):
    return [x**i * y**j for i in range(4) for j in range(4 - i)]


# On y=x^3 the exponents of cubics include 0,...,7 and 9, missing 8.
def lift(roots):
    require(len(roots) == 9 and sum(roots) == 0, "bad input for lift")
    u = [1]
    for r in roots:
        u = [p - r*q for p, q in zip([0] + u, u + [0])]
    require(u[8] == 0 and u[9] == 1, "missing coefficient")
    return {(k % 3, k // 3): a for k, a in enumerate(u) if a}


def value(form, x, y):
    return sum(a*x**i*y**j for (i, j), a in form.items())


def normalized(form, t, u):
    # At projected coordinate u, substitute x = u + t*y.
    c = [0]*4
    for (i, j), a in form.items():
        for k in range(i + 1):
            c[k+j] += a*comb(i, k)*u**(i-k)*t**k
    require(c[3] != 0, "bad projection direction")
    return tuple(Q(c[i], c[3]) for i in (2, 1, 0))


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def cross(u, v):
    return tuple(u[i-2]*v[i-1] - u[i-1]*v[i-2] for i in range(3))


def plane_test():
    roots = (1, 2, 3, 4, 5, 6, 7, 8, -36)
    points = [(x, x**3) for x in roots]
    f = {(3, 0): 1, (0, 1): -1}
    g = lift(roots)
    h = lift(roots[:7] + (9, -37))
    pencil = {k: f.get(k, 0) + 2*g.get(k, 0) for k in f.keys() | g.keys()}
    require(all(value(form, *p) == 0 for p in points for form in (f, g, pencil)), "base")
    require([value(h, *p) == 0 for p in points] == [True]*7 + [False]*2, "seven")
    rows = [monomials(*p) for p in points]
    require(rank(rows) == 8, "rank on the nine points")
    for i in range(9):
        require(rank(rows[:i] + rows[i+1:]) == 8, "rank after one deletion")
    # Recover the projected norm and degree-seven test independently by
    # vector multiplication, then compare at roots and ten regular fibres.
    t = -1
    us = [x - t*y for x, y in points]
    require(len(set(us)) == 9, "collision")
    scale = None
    for u in us + list(range(-10, 0)):
        a, b, c = normalized(f, t, u)

        def reduced(form):
            d, e, v = normalized(form, t, u)
            return v-c, e-b, d-a

        def shift(col):
            v, e, d = col
            return -c*d, v-b*d, e-a*d

        col = reduced(g)
        z = cross(col, shift(col))
        norm = dot(z, shift(shift(col)))
        require(dot(z, reduced(pencil)) == 0, "pencil test")
        if u in us:
            x, y = points[us.index(u)]
            require(norm == 0 and z[0] and z == (z[0], z[0]*y, z[0]*y*y), "simple root")
            require((dot(z, reduced(h)) == 0) == (value(h, x, y) == 0), "minor test")
        else:
            ratio = norm / prod(u-s for s in us)
            if scale is None:
                scale = ratio
            require(ratio != 0 and ratio == scale, "norm factorization")
    print("PASS nine distinct points, all eight-point ranks, seven-point failure, cubic norm")


def grid_and_cusp():
    # Two parallel triples of lines. Every deletion has rank eight
    # and the two products of lines span the space of cubics through it.
    grid = [(x, y) for x in (-1, 0, 1) for y in (-2, 0, 2)]
    rows = [monomials(*p) for p in grid]
    require(rank(rows) == 8, "grid rank")
    for i in range(9):
        require(rank(rows[:i]+rows[i+1:]) == 8, "grid after deletion")
    for x,y in grid:
        require(x**3-x == y**3-4*y == 0, "grid members")
    # On (t^2,t^3), a general cubic lifts powers 0 and 2 through 9.
    # The missing linear term forces a second zero at a singular origin.
    coeff = [1]
    for r in (0, *range(8)):
        coeff = [p-r*q for p,q in zip([0]+coeff, coeff+[0])]
    require(coeff[:2] == [0,0] and coeff[2] and coeff[9] == 1, "double origin")
    exps = {2*i+3*j:(i,j) for i in range(4) for j in range(4-i)}
    f = {(0,2):1, (3,0):-1}
    g = {exps[k]:z for k,z in enumerate(coeff) if z}
    points = [(t*t, t**3) for t in range(8)]
    require(rank([monomials(*p) for p in points]) == 8, "cusp rank")
    require(all(value(h, *p) == 0 for p in points for h in (f,g)), "cusp pencil")
    require((1,0) not in f and (0,1) not in f and g.get((1,0)), "singularity")
    recovered = [0]*10
    for (i,j),z in g.items():
        recovered[2*i+3*j] += z
    require(recovered == coeff, "cusp restriction")
    print("PASS grid pencil and cusp with eight distinct common points")


if __name__ == "__main__":
    plane_test()
    grid_and_cusp()
