"""Exact prices for the forced double at an ordinary triangle.

Use half units on the mean of the same two systems. Convex maxima of
affine costs need checking only at the price endpoints. The full, split
and opposite-letter cases are also calculated by audit_flanks.py.
"""
from fractions import Fraction as Q
from math import comb
from check_exposed import masks
from check_282_cap import require


def slots(H, cover, G, T, U, beta, R, drop, extra):
    # The four blocks have five flanks and four middles. Only three
    # internal shared flanks are beside an ordinary triangle.
    q = H/2 if cover else (H-2)/2
    s = (q-Q(3,2))/2
    half = (q-s)/2
    credit = Q(3,4) if cover else 3
    link = Q(5,8) if cover else Q(3,2)
    reservation = 0 if cover else 3
    fund = Q(3,2) if cover else 3
    one = reservation+half-credit
    end = 3+3*(H-2)/2+cover+q
    first = end+max(reservation, fund-s*cover)
    second = end+max(one, fund+half-credit-3*s*cover)
    accept = q-half
    count = 0
    least = {}
    for i in range(127):
        flanks = [1]+[(i >> j) & 1 for j in (1,3,5)]+[1]
        mid = [(i >> j) & 1 for j in (0,2,4,6)]
        g = [mid[j]+flanks[j]+flanks[j+1] for j in range(4)]
        full = [n == 3 for n in g]
        exposed = [not mid[j] and g[j] == 2 for j in range(4)]
        pairs = sum(flanks[j] and mid[j-1] and mid[j]
                    and (full[j-1] or full[j]) for j in (1,2,3))
        common = any(not flanks[j] and min(g[j-1],g[j]) == 2
                     for j in (1,2,3))
        for corner in ('four','split','opposite'):
            outer = corner == 'four'
            saving = pairs*extra+common*link
            for j, size in enumerate(g):
                if size == 3:
                    continue
                if size <= 1:
                    saving += G-(U if size else 3)
                    continue
                left = full[j-1] if j else outer
                right = full[j+1] if j < 3 else outer
                saving += G-T
                if exposed[j]:
                    arrivals = int(left)+int(right)
                    # At most one reservation on the two isolates.
                    saving += q-reservation-arrivals*(half-credit)
                elif left or right:
                    other = j+1 if left else j-1
                    saving += q-half*(1+(not mid[other]))
            if outer:
                expense = beta+extra+drop
                if sum(full) == 3:
                    saving += min(2*s+fund,4*s+reservation+2*s*cover)
                elif sum(full) == 2 and sum(exposed) == 2:
                    # Adjacent missing middles share a free end.
                    # Separated ones in a full ring have full neighbors.
                    saving += 2*s
            elif corner == 'split':
                expense = beta+extra+(second if full[0] else first)-accept*full[3]-R
                if not cover and sum(full) == 3 and not full[3]:
                    saving += 2*s
            else:
                opposite = T if cover else H+1+2*reservation+(full[0]+full[3])*(half-credit)
                expense = beta+extra+opposite+link-R
            require(saving >= expense, H, i, g, corner, saving, expense)
            least[corner] = min(least.get(corner,100),saving-expense)
            count += 1
    return count, least


def account(H, cover=False):
    q = H/2 if cover else (H-2)/2
    s = (q-Q(3,2))/2
    r = q-s
    R0 = 3+2*(H-2)+cover+q+r-(Q(3,8) if cover else Q(3,2))
    drop = Q(7,8) if cover else Q(3,2)
    R = R0-drop
    G = 3+3*(H-2)/2+r
    T = H+1+q
    U = 3+(H-2)/2+(0 if cover else r)
    h = G-T
    beta = Q(33,8) if cover else r+9
    B = R-G+beta/2
    extra = Q(3,4) if cover else Q(3,2)
    F = 1+4*G-3*R-beta-extra
    Q0 = 1-R+G+T/2-beta-extra-F
    d = Q(1,2) if cover else 0
    c = Q(37,16) if cover else r/2+3+(H-11)/8
    big = (3*(R-G)+beta+extra)/2-c
    eta = beta/2-h
    K = T if cover else H+1+2*r
    I = Q(3,16) if cover else r/2
    shared = Q(5,8) if cover else Q(3,2)
    C0 = 3+3*(H-2)/2+cover+q+(Q(9,8) if cover else 3)
    C1 = 3+3*(H-2)/2+cover+q+(Q(9,16) if cover else I)
    accept = q-r/2
    A = 1+G+T-F
    B1 = 1-R+2*G-F

    require(2*s >= extra and h >= extra and eta >= 0 and beta/2 >= eta)
    for j in (1,2):
        require(8*s-(4-j)*s >= j*extra+(0 if cover else 6))
    if cover:
        require(H-(3-Q(1,2)) >= r and H-2 >= r+Q(1,2))
        require(2*r >= r+Q(1,2))
    require(B >= max(Q0,beta/2) and Q0 >= 0 and big >= c)
    require(1+G-2*c-2*big == F and 1-R+2*G-2*B-extra == F)
    transfer = beta+extra
    require(max(1-R+T-transfer,1-R+G+T/2-Q0-transfer) <= F)
    require(d >= 2*Q0+T-R and T/2+transfer*2 >= G)
    require(A >= max(B1,G) and A+T/2 >= 2*max(B1,G))
    for f in range(2,5):
        require(1-f*R+max(G,T/2+2*transfer)+f*d <= F)
        require(1-f*R+max(G,T/2+transfer,2*transfer)+f*(d+2*eta) <= F)
    require(max(2*B+T-R,drop) <= min(G-extra,3*R/5))
    require(G >= beta+extra+drop and 2*eta <= G)
    mixed = U if cover else 3+(H-2)/2+I
    require(max(3+B+c,U+Q0+c,U+B+c-h+extra,mixed+B+c) <= R)
    require(max(T+c+eta,T-s+c+beta/2,U+c+beta/2) <= R)
    require(G+B == R+beta/2 and T+B == R+eta)
    count = masks(R,G,T,U,B,c,big,beta,Q0,drop,K,cover,cover,cover)
    if cover:
        require(B-max(Q0,beta/2) >= extra and extra <= min(G,3*R/5))
        require(max(G+c,3+2*c)+drop <= R)
    require(max(K+shared,T if cover else T+c,3+2*c,C1-accept) <= R0-4*drop)
    require(max(G+c,T+c,C1,C0-accept) <= R0-2*drop and max(C0,C1) <= R)
    require(2*(R-G-Q0) >= drop)
    # At most one G flank at the opposite corner. A missing
    # flank in a consecutive block costs at least min(h,accept).
    require(max(K+2*eta,K+beta-G+U,
                max(T,H+1+cover+I+3*(not cover))+beta/2+eta) <= R)
    require(G+beta/2+eta-min(h,accept) <= R and U+beta <= R)
    cells, least = slots(H,cover,G,T,U,beta,R,drop,extra)
    alpha = 8*R+2*F
    def deduction(i):
        return alpha*comb(i,2)-i*(i-1)-2*i*(A+max(G,B1))+8*R*(i-3)
    if cover:
        require(alpha == 85 and 4*alpha+24*R == 625)
        require(deduction(4) == 323 and deduction(5) == Q(1365,2))
        require(alpha-2 >= 68 and 8*R >= 2*(A+max(G,B1)))
        require(4*54 <= 323 and 160*54 <= 68*136)
    else:
        require(alpha == 19*H-27 and 4*alpha+24*R == 142*H-222)
        allowance = max(min((82-18)*m,221-4-18*m) for m in range(1,222))
        slack = min(deduction(i)-i*(allowance+(442 if i >= 12 else 0)) for i in range(4,54))
        require(allowance == 163 and slack >= 44)
    print('H, coefficient, deduction, masks, slot checks',H,alpha,4*alpha+24*R,count,cells)
    print('least slot margins',*(str(v) for v in least.values()))


if __name__ == '__main__':
    account(Q(9,2), True)
    for endpoint in (Q(11),Q(31,2)):
        account(endpoint)
