"""A regional exclusion using angular fibres. See deep_cut_96.md.

Only rational and integer arithmetic. The real cubic, displacement,
Fourier and incidence arguments are mathematical inputs.
"""
from collections import Counter
from fractions import Fraction
from math import ceil, isqrt

FIRST = (75, 77, 76, 79, 78, 80, 79, 82, 81, 83, 82, 85,
         84, 86, 85, 88, 87, 89, 88, 91, 90, 92, 91, 93)


def check(ok, *args):
    if not ok:
        raise ArithmeticError(args)


def spectral(m, k, f, eps):
    # The two lower bounds on the order meet at B=66k. After clearing
    # positive denominators, the comparison is concave on each part.
    lower = []
    for y in (0, 1):
        u, ell = m-y, k+y
        g = min(2*f-eps*ell, 2*(f-y*(m-2*y-k)))
        lo = ell*(u-ell+1)-f
        hi = k*(u-u%2)
        check(u > 36 and 0 < lo <= hi and g >= 0, m, k, y)
        for B in (lo, hi, min(hi, max(lo, 66*k))):
            h = max(Fraction(5*B, k)-90, Fraction(6*B, k)-156)
            check(h > u, m, k, y, B)
            lower.append(u-(u+B+g)*h/(u*(h-u)))
    R = min(lower)
    check(0 < R < m-1, m, k, R)
    return R


def ceil_sqrt(x):
    floor = isqrt(int(x))
    return floor+(floor*floor < x)


class Region:
    def __init__(self, n, m, counts):
        self.counts = counts
        self.n, self.m, self.k = n, m, n-m
        self.eps = int(n % 2 == 0)
        self.f = n-4-2*(n % 3 == 0)
        self.c = self.k+1
        self.g = 2*self.f-self.eps*self.k
        self.D = self.c*m+self.g-(m % 2)*self.k
        self.R = spectral(m, self.k, self.f, self.eps)

    def parity(self, x):
        return x+(x-self.eps) % 2

    def run(self):
        m, c, g, R = self.m, self.c, self.g, self.R
        par = self.parity
        ok = [j for j in range(m+1) if (j-2*c)*(m-j) <= g]
        M, H = max(zip(ok, ok[1:]), key=lambda p: p[1]-p[0])
        a = m-M
        b = max(j for j in range(m) if 2*j < H and 2*j*j < R*R)
        d = b+1-c
        check(d > 0 and a > 2, self.n, m, a, d)
        s0 = max(j for j in range(m+1) if j*par(d)+(m-j)*self.eps <= g
                 and 2*j*d-j*(j-1) <= g)
        check((m-s0)*(m-2*s0) > self.D and
              all(y*(m-2*y-self.k) > self.f for y in range(2, s0+1)),
              self.n, m, s0)
        self.counts['sizes'] += 1
        cases = set()
        for s in range(s0+1):
            for q in range(d):
                t = c+q
                far = ceil_sqrt(R*R-t*t)-c
                strong = H-t-c
                if 2*t >= R:
                    strong = min(strong, ceil(3*t-4*t**3/(R*R))-c)
                for j in range(s+1):
                    self.counts['layers'] += 1
                    available = 2*a-3*s-j
                    z = max(d, strong) if available > 0 else d
                    high = max(far, z)
                    extra = j*par(high)+(s-j)*par(z)+(m-s)*self.eps
                    if (extra > g or 2*(j*high+(s-j)*z)-s*(s-1) > g
                            or 2*j*high-j*(j-1) > g):
                        continue
                    for p in range(q+1):
                        h = m-2*c-p-q-2*s
                        v = max(1, (available+1)//2, h if h > s else 0)
                        if extra+v*(par(p)+par(q)-2*self.eps) > g:
                            continue
                        check(h > s, 'common', self.n, m, s, p, q, j)
                        cases.add((s, p, q, z, h, v))
        for s, p, q, z, h, v in sorted(cases):
            self.counts['arcs'] += 1
            self.interior(s, z, h, v)
            for left, right in {(p, q), (q, p)}:
                self.endpoint(s, left, right, z, v)
        return M, H, b, s0

    def endpoint(self, s, p, q, z, v):
        # The common label is 0. A and B are the two fibre sizes.
        m, c, k, par = self.m, self.c, self.k, self.parity
        for A in range(max(v, m-c-q-2*s), m-s-v+1):
            for B in range(v, m-s-A+1):
                self.counts['endpoint'] += 1
                r = m-s-A-B
                free = s
                if (s and r == 0 and B-c-q >= s and
                        A*A+B*B+s*s-A*B-A*s-B*s < self.R**2):
                    free = 0
                O = max(0, A-free-k)
                T = max(0, A-r-k)
                cross = s*O+r*T
                charged = s*par(max(z, O))+r*par(T)
                for closed in (False, True):
                    # Either M >= B-1 or M=0. Use the lower endpoint.
                    M = 0 if closed else B-1
                    D0 = A*(m-2*B)-r*r-s*s+2*M
                    D1 = B*(m-A-2*s)+M
                    if D0+D1+s*(c+z) > self.D:
                        continue
                    ext = 0
                    if closed and 2*B > A:
                        check(B <= A, 'coset', self.n, m, A, B)
                        ext = max(0, (A-2*k)*(A-B)-A)
                    g0 = max(A*par(p), D0-c*A, cross+ext)
                    g1 = max(B*par(max(q, m-A-2*s-c)), D1-c*B)
                    check(g0+g1+charged > self.g, 'endpoint', self.n, m,
                          s, p, q, A, B, r, closed)

    def interior(self, s, z, h, v):
        # A,B,T are the endpoint and common-label sizes. Q counts
        # successes with the three labels in a specified order.
        m, c, k, par = self.m, self.c, self.k, self.parity
        for A in range(v, m-s-v-h+1):
            for B in range(A, m-s-A-h+1):
                for T in range(h, m-s-A-B+1):
                    self.counts['interior'] += 1
                    r = m-s-A-B-T
                    O = max(0, A+T-s-k)
                    I = max(0, A+B-s-r-k)
                    if 2*(s*O+r*I) > self.g:
                        continue
                    spare = self.g-s*par(max(z, O))-r*par(I)-T*self.eps
                    need = (A+B)*(m-c)-r*r-2*s*B-s*s-spare
                    Q = min(A*B, A*T, B*T)
                    if 4*Q < need:
                        continue
                    self.counts['equal'] += 1
                    check(s == 1 and r == 0 and A == B == T == k+3
                          and 25 <= A <= 30 and self.eps == 1
                          and need > 4*(A*A-A+1), 'interior', self.n,
                          m, s, A, B, T, need, Q)
                    # Odd orders use matching alone. At even orders
                    # the single-coset order argument is also needed.
                    perfect = A//2
                    check(A % 2 or (4*perfect > A+24 and 3*perfect > A+12),
                          'perfect matching', A)
                    check(7*A-4 > self.g, 'equal', A)


def run():
    counts = Counter()
    for n, first in enumerate(FIRST, 96):
        for m in range(first, (4*n+13)//5+1):
            Region(n, m, counts).run()
    return counts


if __name__ == '__main__':
    print('PASS angular fibres', dict(run()))
