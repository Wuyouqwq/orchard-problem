"""Independent direct enumeration for deep_cut_96.md. No imports from
the proposal code. Scan heavy counts, loss gaps, both endpoint orders,
and every remaining common-fibre count by exact arithmetic.
"""
from collections import Counter
from fractions import Fraction

LIMITS = {
    96: 75, 97: 77, 98: 76, 99: 79, 100: 78, 101: 80,
    102: 79, 103: 82, 104: 81, 105: 83, 106: 82, 107: 85,
    108: 84, 109: 86, 110: 85, 111: 88, 112: 87, 113: 89,
    114: 88, 115: 91, 116: 90, 117: 92, 118: 91, 119: 93,
}


def require(value, *data):
    if not value:
        raise ValueError(data)


def direct(n, k, stats):
    m = n-k
    c = k+1
    f = n-(6 if n % 3 == 0 else 4)
    e = (n-1) % 2
    G = 2*f-e*k
    par = lambda x: x+((n-1-x) % 2)
    F = m+2*k*(m//2)+G
    R = m
    for u in (m, m-1):
        g = 2*f-max((n-u)*e, 2*(m-u)*(2*u-n))
        for B in range((n-u)*(2*u-n+1)-f, 2*(u//2)*k+1):
            h = max(t*(B-k*(6+(t-1)*(t-2))) for t in (6, 5))
            require(h > u*k, n, m, u, B, h)
            R = min(R, u-Fraction(h*(u+g+B), u*(h-k*u)))
            stats['B'] += 1
    require(0 < R < m-1, n, m, R)
    R2 = R*R
    missing = [y for y in range(m+1) if (m-y-2*c)*y > G]
    a, H = max(missing)+1, m-min(missing)+1
    require(a > 2 and set(missing) == set(range(m-H+1, a)), n, m, a, H)
    d = next(j for j in range(m) if 2*(j+c) >= H or 2*(j+c)**2 >= R2)
    require(d > 0, n, m, d)
    outside = [s for s in range(m+1) if s*(par(d)-e) <= G-m*e
               and s*(2*d+1-s) <= G]
    for y in range(max(outside)+1):
        require((m-y)*(m-2*y) > F and (y <= 1 or y*(m-k-2*y) > f), n, m, y)

    def ends(s, z, p, q, v):
        for Y in range(v, c+q+s+1):
            for X in range(max(v, m-c-q-2*s), m-s-Y+1):
                stats['ends'] += 1
                t = m-s-X-Y
                w = s
                if t == 0 and Y >= s+q+c and (X-Y)**2+(Y-s)**2+(X-s)**2 < 2*R2:
                    w = 0
                O, I = max(0, X-w-k), max(0, X-t-k)
                left = G-s*par(max(O, z))-t*par(I)
                # All M allowed by the total-failure inequality.
                bound = F-s*(c+z)-X*m-Y*m+3*X*Y+2*s*Y+s*s+t*t
                for M in range(min(X*Y, bound//3)+1):
                    if 0 < M < Y-1 or (M == 0 and X < Y):
                        continue
                    stats['M'] += 1
                    need = max(0, (X-Y)*(X-2*k)-X) if not M and X < 2*Y else 0
                    A = max(X*par(p), X*(m-c-2*Y)+2*M-t*t-s*s, t*I+s*O+need)
                    B = max(Y*par(q), Y*par(m-X-2*s-c), Y*(m-X-2*s-c)+M)
                    require(A+B > left, 'endpoint', n, m, s, p, q, X, Y, M)

    def middle(s, z, h, v):
        for T in range(h, m-s-2*v+1):
            for X in range(v, m-s-v-T+1):
                for Y in range(v, m-s-T-X+1):
                    stats['middle'] += 1
                    r = m-s-X-Y-T
                    I = max(0, X+Y-k-s-r)
                    O = max(0, min(X, Y)+T-k-s)
                    if 2*(s*O+r*I) > G:
                        continue
                    left = G-s*par(max(O, z))-r*par(I)-e*T
                    for Q in range(min(X*Y, T*X, T*Y), -1, -1):
                        stats['Q'] += 1
                        right = 4*Q+2*s*max(X, Y)+r*r+s*s+left
                        if right < (m-c)*(X+Y):
                            break
                        require(e and s == 1 and r == 0 and 25 <= X <= 30
                                and X == Y == T == k+3 and X*Y-Q < X-1,
                                'interior', n, m, X, Y, T, Q)
                        for marks in range(X//2+1):
                            if 2*marks == X and 4*marks > X+24 and 3*marks > X+12:
                                continue
                            loss = 2*X*(X-1)-X-4*k*marks
                            require(loss+T+O > G, n, m, X, marks, loss, T, O)

    thresholds = {}
    for t in range(c, c+d):
        z = H-t-c
        if 4*t*t >= R2:
            z = min(z, next(j for j in range(m+1)
                            if (3*t-j)*R2 <= 4*t**3)-c)
        j0 = next(j for j in range(m+1) if (j+c)**2+t*t >= R2)
        thresholds[t] = z, j0
    for s in outside:
        for p in range(d):
            for q in range(d):
                stats['pivots'] += 1
                z, j0 = thresholds[c+max(p, q)]
                h = m-2*(s+c)-p-q
                options = set()
                for j in range(s+1):
                    low = d if 2*a <= 3*s+j else max(d, z)
                    high = max(low, j0)
                    if 2*j*high > G+j*(j-1):
                        continue
                    if 2*(s*low+j*(high-low)) > G+s*(s-1):
                        continue
                    room = G-(m-s)*e-s*par(low)-j*(par(high)-par(low))
                    v = max(1, a-(3*s+j)//2)
                    unit = par(p)+par(q)-2*e
                    if room < v*unit:
                        continue
                    require(h > s, 'partner', n, m, s, p, q, j)
                    if room >= h*unit:
                        options.add((low, max(v, h)))
                for low, v in options:
                    ends(s, low, p, q, v)
                    if p <= q:
                        middle(s, low, h, v)
    stats['sizes'] += 1


if __name__ == '__main__':
    stats = Counter()
    for n, low in LIMITS.items():
        for k in range(1, n-low+1):
            if n-k < 4*k+14:
                direct(n, k, stats)
    print('PASS direct angular replay', dict(stats))
