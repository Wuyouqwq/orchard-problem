"""Replay the integer orbit counts for intermediate overlaps at 240..251.

Use the actual cardinalities in the split and complete models. Combine
path counts by dynamic programming instead of isolating one large class.
The input consists only of counts, with no geometric configurations.
"""
from functools import cache
from fractions import Fraction as Q


def check(condition, *data):
    if not condition:
        raise ArithmeticError(data)


@cache
def other_models(m):
    # Three different incomplete runs with a literal sum. Then two
    # runs with one repeated. Subtract 3 from the larger repeated index.
    candidates = [(m*m+3)//2]
    for t in range(6,m-5):
        h = t-5
        p = m-t-2
        # The largest p terms of the triangle of pair counts.
        triangle = list(range(1,h+1))+list(range(1,h))
        candidates.append(3*sum(sorted(triangle,reverse=True)[:p]))
    # Complete pivot orbit and two different incomplete runs of
    # lengths a <= b strictly less than the step order.
    two=length=0
    for b in range(6,m//2):
        for a in range(6,min(b,m-2*b-1)+1):
            two=max(two,6*(a-2)*(b-2))
            length=max(length,a+b-4)
    return max(candidates),two,length


@cache
def runs(length,j):
    # For l entries on the short runs the opposite set has at most
    # j-l entries. Each increasing chain uses distinct sums. Extend
    # the list of chains to the balanced split of l, even when the
    # opposite set is the smallest one.
    best=0
    for l in range(min(length,j)+1):
        chains=sum(min(j-l,r) for r in range(l-1,0,-2))
        best=max(best,6*chains)
    if j>=172:
        check(best<=98*j,length,j,best)
    return best


@cache
def partition(capacity,full_rate,two,length):
    best=[0]
    for j in range(1,281):
        full=min(2*j*j//3,full_rate*j//5)
        cap=max(capacity,min(two,runs(length,j))) if length else max(capacity,two)
        incomplete=min((j*j+3)//2,cap)
        best.append(max([full,incomplete]+[best[i]+best[j-i] for i in range(1,j//2+1)]))
    return best


def overlap(n,k,x,M,d,g):
    m=n-k
    y=m-x
    if n<=242:
        check(179<=m<=188 and 53<=k<=62 and 53<=y<=75 and M<=78)
        check(4*d+1200<m*m and max(2*y,m-(y+1)//2)<=154)
    else:
        check(182<=m<=195 and 54<=k<=64 and 55<=y<=78 and M<=78)
        check(4*d+1452<m*m and m-(y+1)//2<=159)
    check(d<(M+1)*(m-M-1))
    # The step of a single long run would generate only low losses.
    # Test all retained coset sizes possible for such a run.
    for u in range(161,m+1):
        s=m-u
        check(M+(s+1)<m-M and u*(u-s)>d and x>M)
        check(y>2*s or s*(u-s-k-1)>g)
    # One run of length at most 160. The three increasing ranks
    # become distinct entries in 152 positions after removing the gaps.
    partial,two,length=other_models(m)
    partial=max(partial,(3*152**2+3)//4)
    # P,Q,Q with one complete orbit. Count by the actual population
    # p,q of the two orbits, even if some positions lie in other runs.
    for p in range(6,m-11):
        for q in range(12,m-p+1):
            if p==q:
                continue
            outside=m-p-q
            valid_involution = y<=2*outside or y>=2*min(p,q)
            losses=p*(p-outside)+2*outside*(q-outside)+max(q*(q-p),2*q*(p-q))
            if not valid_involution and losses>d:
                continue
            rows=((p-2)*(q-7)+1)//2 if q>p else (q-5)*(q-6)//2
            partial=max(partial,6*rows)
    check(3*max(partial,two)<=2*(m-7)**2,m,y,partial,two)
    if n<=242:
        check(4*partial<=3*(m-20)**2+12 and length<=120,m,y,partial,length)
    size=max(b*r for b in (1,2) for r in range(1,m//b+1)
             if y>=r or y<=2*(m-b*r))
    rate=max(409,3*size-33)
    check(size<=159 and rate<=445)
    if n<=242:check(size<=154 and rate<=430)
    best=partition(partial,rate,two,length if n<=242 else 0)
    U=k*(m-k+1)
    S=max(x*y-m,U+max(0,(x-2*k-2)*y))
    Qn=n-2*(n%3==0)
    price=Q(185*Qn,2)-685 if n<249 else Q(377*Qn,4)-692
    if n<246:price=Q(369*Qn,4)-684
    if n<243:price=Q(183*Qn,2)-672
    left=price-m*k-Q(9*S,8)+Q(2*(Qn-4)+S-U,16)
    check(0<=left//9<=280 and 3*Q(17,16)>Q(9,10))
    diff,b=min((m*(m-1)-S-8*b-best[b]-3*Q(10,9)*(left-9*b),b)
               for b in range(left//9+1))
    check(diff>0,n,k,x,b,diff)
    return diff,b
