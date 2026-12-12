"""Second check of the overlap obstruction at 252..254.

Search only integer label sums and path counts. The Lean argument splits
at 204 paths. Here a dynamic program permits every partition instead.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache


def check(ok,*args):
    if not ok: raise ArithmeticError(args)


@cache
def capacities(m):
    # Incomplete model. Drop the wraparound gap and the requirement
    # that at least one pivot be deep. Retain both linear gaps.
    sums=Counter()
    for i in range(1,m-1):
        for j in range(i+4,m-1):
            for k in range(j+4,m-1):
                sums[i+j+k]+=1
    total=6*max(sums.values())
    # Q complete and P incomplete. Test both parities.
    for l in range(6,(m+1)//2):
        n=m-l
        even=(l-2)*(n-7)//2
        total=max(total,6*max(even,(l-2)*(n-7)-even))
    # Repeated incomplete partners on the same run.
    for t in range(12,(m+1)//2):
        total=max(total,6*sum(t-5-i for i in range(1,t-5)))
    # Two separate incomplete runs.
    for y in range(6,m//2+1):
        for x in range(6,min(y,m-2*y)+1):
            total=max(total,6*(x-2)*(y-2))
    check(4*total<=3*(m-8)**2+12,m,total)
    # Permit every class to use either the two-cycle rule or the
    # increasing-chain estimate. The rate for a complete pair here
    # needs at most 163 positions, checked separately at each overlap.
    bound=[0]
    for j in range(1,256):
        full=min(102*j,3*j*j//4)
        partial=min(total,(j*j+3)//2,((3*m-33)*j)//5)
        single=max(full,partial)
        bound.append(max([single]+[bound[t]+bound[j-t] for t in range(1,j//2+1)]))
    return bound


def gap(n,k,x):
    m=n-k
    rem=m-x
    check(191<=m<=195 and 64<=rem<=71,n,k,x)
    # A translated complete orbit either meets another complete orbit
    # in full or contributes only to the points outside the full orbits.
    for count in (1,2):
        for order in range(1,1+m//count):
            if order<=rem or rem<=2*(m-count*order):
                size=count*order
                check(size<=163 and Q(3*size-23,5)<=102)
    U=k*(m-k+1)
    forced=max(0,(x-2*k-2)*rem)
    low=max(U+forced,x*rem-m)
    q=n-2*(n%3==0)
    price=Q(377*q,4)-692
    # Price in original nine-unit terms. As S increases by one the
    # available money decreases by at least 17/16. Each omitted
    # direction costs 9/10 and can save at most three in the count.
    left=price-m*k-Q(9*low,8)+Q(2*(q-4)+low-U,16)
    check(left>=0 and 3*Q(17,16)>Q(9,10))
    curve=capacities(m)
    check(left//9<=254)
    diff=[]
    for b in range(left//9+1):
        v=(left-9*b)*Q(10,9)
        diff.append((m*(m-1)-low-curve[b]-8*b-3*v,b))
    margin,b=min(diff)
    check(margin>0,n,k,x,b,margin)
    return margin,b
