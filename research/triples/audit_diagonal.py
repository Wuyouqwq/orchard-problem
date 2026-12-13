"""Independent overlap and population calculations for 228 through 239.

Enumerate the numerical populations, and combine all class sizes by
dynamic programming, independently of the two affine bounds in Lean.
"""
from fractions import Fraction as Q
from functools import cache
from audit_density import check, other_models, partition, runs


@cache
def cycle_rate():
    high=Q(0)
    for s in range(1,79):
        for w in range(s+1):
            # Single users in two colors. Every repeated user loses
            # a loop and at least six minus the missing users.
            single=s-w
            z=2*(single//2)*(single-single//2)+w*(2*single+w-1-max(0,s-72))
            for r in range(1,79):
                high=max(high,Q(3*min(72*r,z),r+s+w))
    check(high<=82,high)
    return high


@cache
def populations(m,y,d,tight):
    limit=(153 if m<172 else 155 if m<174 else 157) if tight and m<176 else (159 if tight else 165) if m<177 else (160 if tight else 166)
    partial,two,length=other_models(m)
    partial=max(partial,(3*(limit-8)**2+3)//4)
    for p in range(6,m-11):
        for q in range(12,m-p+1):
            if p==q:continue
            s=m-p-q
            if 2*s<y<min(p,q):continue
            inv=y<=2*s or 2*min(p,q)<=y
            losses=p*max(0,p-s)+2*s*max(0,q-s)+max(q*(q-p),2*q*(p-q))
            if not inv and losses>d:continue
            # Distinct pairs on the complete repeated orbit, or a
            # single run used twice beside the full pivot orbit.
            rows=((p-2)*(q-7)+1)//2 if q>p else (q-5)*(q-6)//2
            partial=max(partial,6*rows)
    check(3*max(partial,two)<=2*(m-7)**2+2,m,y,d)
    if tight:
        check(partial<=3*(m-7)**2//5+3 and length<=118,m,y,d)
        check(all(runs(length,j)<=95*j for j in range(164,279)))
    return partial,two,length


def diagonal(n,k,x,d,g):
    m=n-k
    y=m-x
    tight=(176 if n<237 else 177)<=m<=184 and 53<=y<=69 and m*m-4*d>768 and m-2*y>=39
    if n<234:
        tight=(170<=m<=182 and 50<=y<=74 and m*m-4*d>1100
               and m-2*y>=34 and d<78*(m-78))
        check(tight,n,k,x,m,y,d)
    check(170<=m<=188 and 50<=k<=63 and 47<=y<=81 and m-2*y>=26)
    check(m*m-4*d>600 and x>82)
    # The first loss gap forces all powers of the step of a very
    # long run to have low loss. A translate off its coset could
    # cover at most twice the number of outsiders.
    low=76 if m<172 else 77 if n<234 else 79 if tight else 82
    limit=(153 if m<172 else 155 if m<174 else 157) if tight and m<176 else (159 if tight else 165) if m<177 else (160 if tight else 166)
    check(all(i*(m-i)>d for i in range(low+1,m-low)))
    check(low+m-limit<m-low and 2*(m-limit-1)<y)
    # Full orbits, using the actual overlap and actual outlier bound.
    sizes=[]
    for mult in (1,2):
        for N in range(1,m//mult+1):
            s=m-mult*N
            if y<N and y>2*s:continue
            if mult==1 and s*(N-s-k-1)>g:continue
            sizes.append(mult*N)
            if tight:
                check(N<=(144 if mult==1 else 78),m,y,N,mult)
    check(max(sizes)<=164)
    if tight:
        check(cycle_rate()<=82)
        rate=410
    else:
        rate=max(409,3*max(sizes)-33)
        check(rate<=460)
    partial,two,length=populations(m,y,d,tight)
    best=partition(partial,rate,two,length)
    # S-g-v directions at internal pivots correspond to the two-in,
    # one-out triples. The off-diagonal rectangles require S-v >= H.
    q=n-2*(n%3==0)
    H=(x-2)*y
    U=k*(m-k+1)
    T=max(H,U+max(0,H-2*k*y))
    E=2*(q-4)
    # Maximize g+v over all allowed integer g and v at S=T.
    gv=max(i+min((E-i)//2,T-H) for i in range(min(E,T-U)+1))
    price=Q(175*q,2)-641 if n<231 else Q(177*q,2)-648 if n<234 else Q(179*q,2)-652 if n<237 else 91*q-664
    left=price-m*k-Q(9*T-gv,8)
    check(0<=left//9<=278)
    # Increasing S by one reduces the available amount by >= 7/8.
    # One unit left over pays for at most 10/3 directions.
    check(Q(7,8)*Q(10,3)>1)
    diff,b=min((m*(m-1)-T-8*b-best[b]-Q(10,3)*(left-9*b),b)
               for b in range(left//9+1))
    check(diff>0,n,k,x,b,diff)
    return diff,b,tight
