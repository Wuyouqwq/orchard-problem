"""Far-edge payments at 207 through 212, in exact half units.

All comparisons use exact rational numbers. See audit_far_edge.py for a
separate calculation by individual request choices and costs.
"""
from fractions import Fraction as Q
from math import comb
from itertools import product
from check_corners6 import bit
from check_282_cap import require


def masks(R,G,T,U,B,c,big,beta,Q0,drop,few,cover,fee):
    count=0
    for f in range(1,64):
        sectors=f.bit_count()
        if sectors<2:continue
        for x in range(64):
            g=sum(not (bit(f,i-1) or bit(f,i) or bit(x,i-1) or bit(x,i) or bit(x,i+1))
                  for i in range(6))
            opp=sectors==2 and any(bit(f,i) and bit(f,i+3) for i in range(3))
            two=opp and x.bit_count()==2 and all(
                bit(x,i-1) and bit(x,i+2) for i in range(6) if bit(f,i))
            if two:
                # If one of the four double requests is absent the
                # other three can pay the corresponding fees directly.
                require(3+3*(big+fee)+beta/2<=2*R)
            cost=(G if g==3 else few) if not x else [3,U,T,G][g]
            for i in range(6):
                if not bit(f,i):continue
                exceptional=bit(x,i)+bit(x,i+1)
                rates=[]
                for ray,step in [(i,-1),(i+1,1)]:
                    if bit(x,ray) and not bit(f,i+step):
                        rate=Q0 if bit(x,ray+step) else B
                    elif not bit(x,ray) and bit(x,ray+step) and not (bit(f,i+step) or bit(f,i+2*step)):
                        rate=big+(0 if two or not cover else fee) if bit(f,i+3*step) else c+fee*cover
                        if cover and exceptional == 1:
                            rate -= drop
                    else:rate=0
                    rates.append(max(beta/2,rate))
                # With two regular sides and i apex requests paid,
                # take the larger of the full and special allowances.
                cost+=sum(rates)
                if exceptional==0:
                    cost+=max(0,max(rates)+2*drop-sum(rates),3*drop-sum(rates))
                if cover and exceptional==2 and rates==[B,B]:cost-=Q(3,4)
                # With one exceptional neighbor the larger of the
                # actual request and beta/2 covers the far edge in
                # the six-direction account. Keep the old cover reserve.
                if cover and exceptional == 1:
                    cost += drop
            if not x and opp:
                if not cover:cost+=3
            if opp and x in (21,42):
                cost-=Q(3,2)
            require(cost<=sectors*R,f,x,cost,R)
            count+=1
    return count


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
        common = sum(not flanks[j] and min(g[j-1],g[j]) == 2
                     for j in (1,2,3))
        for corner in ('four','split','opposite'):
            outer = corner == 'four'
            saving = pairs*extra+common*link
            # Both internal pairs are unproposed when both
            # outer shared flanks are absent but all middles G.
            if all(mid) and flanks[1:4] == [0,1,0]:
                saving += extra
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
            # A full ordinary block sends a single with no middle credit.
            # Enhance exactly one rejection, never at a four-letter sender.
            separated = (sum(full) == sum(exposed) == 2 and
                         not any(exposed[j] and exposed[j+1] for j in range(3)))
            end_only = sum(full) == 3 and exposed[3]
            if cover and ((outer and separated) or (corner == 'split' and end_only)):
                require(any(exposed[j] and full[k] for j in range(4)
                            for k in range(4) if abs(j-k) == 1))
                saving += Q(1,4)
            if outer:
                saving += extra*(mid[0]+mid[3])
                expense = beta+extra+drop
                if sum(full) == 3:
                    saving += min(2*s+fund,4*s+reservation+2*s*cover)
                    if cover and full[0] and full[3]:
                        saving += Q(1,2)
                elif sum(full) == 2 and sum(exposed) == 2:
                    # Two separate ends, or a second payment at a
                    # common G with six D. Otherwise lose a reservation.
                    saving += 2*s+min(2*s,reservation)
            elif corner == 'split':
                saving += extra*full[3]
                # A missing flank between B and Z leaves the two
                # flags on the YZ side unproposed.
                if not flanks[3] and mid[2] and mid[3]:
                    saving += extra
                expense = beta+extra+(second if full[0] else first)-accept*full[3]-R
                two_missing = sum(full) == sum(exposed) == 2 and exposed[3]
                if end_only or (not cover and two_missing):
                    saving += s if cover else 2*s
            else:
                opposite = T if cover else H+1+2*reservation+(full[0]+full[3])*(half-credit)
                expense = beta+extra+opposite+link-R
            require(saving >= expense, H, i, g, corner, saving, expense)
            least[corner] = min(least.get(corner,100),saving-expense)
            count += 1
    return count, least


def account(H, cover=False, separate=False):
    require(not cover or not separate)
    q = H/2 if cover else (H-2)/2
    s = (q-Q(3,2))/2
    r = q-s
    R0 = 3+2*(H-2)+cover+q+r-(Q(3,8) if cover else Q(3,2))
    drop = Q(11,8) if cover else Q(3) if separate else Q(23,8)
    R = R0-drop
    G = 3+3*(H-2)/2+r
    T = H+1+q
    U = 3+(H-2)/2+(0 if cover else r)
    h = G-T
    beta = Q(41,8) if cover else r+(Q(21,2) if separate else Q(77,8))
    B = R-G+beta/2
    extra = Q(3,4) if cover else Q(3)
    F = 1+4*G-3*R-beta-extra
    Q0 = (1-R+G+T/2-beta-extra-F) if cover else H-11
    d = 0
    big = (2*R-3)/4
    c = (3*(R-G)+beta+extra)/2-big
    fee = Q(5,16) if cover else 0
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
        require(8*s-(4-j)*s >= j*extra+(0 if cover else 3))
    if cover:
        require(H-(3-Q(1,2)) >= r and H-2 >= r+Q(1,2))
        require(H-(3-Q(1,2)) >= 2 and H-2 >= 2+Q(1,2))
        require(2*r-2 >= 4*s and 2*r-Q(3,2)-Q(1,2) >= 4*s)
    require(B >= max(Q0,beta/2) and Q0 >= 0 and big >= c and G+Q0 <= R)
    require(1+G-2*c-2*big == F and 1-R+2*G-2*B-extra == F)
    # Only payments between adjacent ordinary centers use this amount.
    transfer = beta+extra-(Q(9,4) if separate else 0)
    if separate:
        require(transfer == 1-R+G+T/2-Q0-F)
    require(max(1-R+T-transfer,1-R+G+T/2-Q0-transfer) <= F)
    require(d >= 2*Q0+T-R and T/2+transfer*2 >= G)
    require(A >= max(B1,G) and A+T/2 >= 2*max(B1,G))
    for f in range(2,5):
        for t in range(5-f):
            untouched = [G,T/2,U/3][t] if f == 2 else 0
            require(1-f*R+t*transfer+f*d+max(untouched+2*eta*(f-t),2*eta*(f-(t+1)//2)) <= F,f,t)
    # Two boundary requests require two exceptional neighbors.
    # At most half of the corners of a long face can have both.
    regular = max(beta/2, drop, 4*fee)
    require(2*B+T-R <= G-extra and regular <= 3*R/5)
    require(max(2*B+T-R,regular)+regular <= 6*R/5)
    require(drop <= beta/2)
    require(cover or drop <= min(h,extra))
    require(G >= beta+extra+drop and 2*eta <= G)
    mixed = U if cover else 3+(H-2)/2+I
    require(max(3+B+c,U+Q0+c+fee,mixed+B+c-fee) <= R)
    require(max(T+c+eta,T-s+c+beta/2-extra,U+c+beta/2) <= R+fee)
    require(G+B == R+beta/2 and T+B == R+eta)
    # An adjacent pair of exterior failures. A fourth neighbor
    # with a deficiency can fund both of the weak recipients.
    weak = max(0,U+B+c-R)
    require(h>=2*weak and big>=c+fee)
    for f in (3,4):
        require(1-(4-f)*2*(c-weak)-(2*f-4)*2*big <= F)
    require(B-max(Q0,beta/2)>=Q(3,2) and G-T/2>=extra+Q(3,4))
    count = masks(R,G,T,U,B,c,big,beta,Q0,drop,K,cover,fee)
    require(G>=4*fee+extra and 2*fee<=3*R/5)
    require(max(T+c+fee,3+2*(c+fee))+drop/2<=R)
    require(2*G-2*extra>=4*fee and 3*R/5>=2*fee)
    if cover:
        require(B-max(Q0,beta/2) >= extra and extra <= min(G,3*R/5))
    require(2*(R-G-Q0) >= drop and max(C0,C1) <= R)
    # Full, split with pair facing right or left, or cheap.
    for ring in product('Frlc',repeat=4):
        if ring == ('F',)*4:
            continue
        bill=0
        for j,kind in enumerate(ring):
            l,r_=ring[j-1],ring[(j+1)%4]
            if kind=='F':
                bill += R0-extra*(l=='F')
            elif kind in 'rl':
                a,b=(l,r_)if kind=='r' else (r_,l)
                bill += (C1 if a=='F' else C0)-(accept+extra)*(b=='F')
                if kind=='r' and r_=='l':
                    bill-=extra
            else:
                bill+=max(K+shared,G)
        require(bill<=4*R,ring,bill,4*R)
    # A missing flank at Y. Use WA after acceptance, or the
    # deficiency at A. Pay X separately on the opposite side.
    require(max(K+2*eta-min(s,h,extra),K+beta-G+U,
                max(T,H+1+cover+I+3*(not cover))+beta/2+eta-min(h,s+extra)) <= R)
    require(max(G+beta/2+eta-min(h,accept)-min(h,extra),U+beta) <= R)
    require(q-I-(r/2-(Q(3,4) if cover else 3)) >= extra)
    cells, least = slots(H,cover,G,T,U,beta,R,drop,extra)
    alpha = 8*R+2*F
    def deduction(i):
        return alpha*comb(i,2)-i*(i-1)-2*i*(A+max(G,B1))+8*R*(i-3)
    if cover:
        require(alpha == Q(82) and 4*alpha+24*R == 601)
        require(deduction(4) == 305 and deduction(5) == Q(1299,2))
        require(alpha-2>=64 and 8*R>=2*(A+max(G,B1)))
        require(4*54<=305 and 160*54<=64*136)
    elif separate:
        require(alpha==19*H-36 and 4*alpha+24*R==142*H-294)
        z=max(min(64*j,209-4-18*j) for j in range(1,210))
        slack=min(deduction(i)-i*(z+418*(i>=12)) for i in range(4,54))
        require(z==151 and slack>=38,z,slack)
    else:
        require(alpha==19*H-34 and 4*alpha+24*R==142*H-283)
        z=max(min(64*j,212-4-18*j) for j in range(1,213))
        slack=min(deduction(i)-i*(z+424*(i>=12)) for i in range(4,54))
        require(z==154 and slack>=48,z,slack)
    print('H, coefficient, deduction, masks, slot checks',H,alpha,4*alpha+24*R,count,cells)
    print('least slot margins',*(str(v) for v in least.values()))


if __name__ == '__main__':
    account(Q(9,2), True)
    for endpoint in (Q(11),Q(31,2)):
        account(endpoint)
