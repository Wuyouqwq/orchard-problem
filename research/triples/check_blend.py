"""Checks local to the signed and mixed prices. The allocations use label
triples only. No configuration, allowable sequence or point order is searched.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb
import os

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

from blend_data import STATS
from check_six import L, weight, cost, cycles, other, require
from audit_282 import arc, split, cycles as other_cycles
from audit_range import cost as reverse_cost


def labels():
    count = Counter()
    for a in range(13,42):
        r = 4500 if a<25 else STATS[a][0]
        rows = [list(L.arc(a,t)) for t in range(3)]+[list(g) for _,g in other(a,False)]
        for g in rows:
            require(not cost(weight(g),r),a,"forward")
            count["forward"] += 1
        for g in arc(a)+list(split(a)):
            result = reverse_cost([(6,x,y,z) for w,x,y,z in g if w],r)
            require(not result,a,"reverse")
            count["reverse"] += 1
        if 24<=a and not a%2:
            for calc in (cycles,other_cycles):
                require(all(500*w<=j*r for j,w in calc(a//2).items()),a,"grid")
                count["grid"] += 1
        if a<25:
            require(r+500*Q(19,40)*(a-13)<=18*500)
        else:
            require(a==25 or STATS[a-1][0]<=r)
    print("Short class allocations",dict(count))


def rich():
    # On a recognized reducible triple, every off-conic pivot belongs
    # to the set of points incident to a line of size >=4. The ordered
    # incidences from those pivots to points outside that set can be
    # billed to their actual targets, with two credits per target.
    for a in range(4):
        for outside in range(4-a):
            require(a*outside<=2*(3-a))
    # The defect budget is at most 199, hence at most 132 such pivots.
    require(2*199//3==132)
    worst = Q(10**6)
    for i in range(4,21):
        require(3*i<=2*comb(i,2))
        # The remaining paths use a different partner on this line
        # at each assigned column. Pay twice the recognized count
        # and the ordinary mixed bonus, on the same assigned columns.
        saving = 173*comb(i,2)-i*(i-1)-144*i+192*(i-3)
        cover = 305 if i==4 else 64*comb(i,2)
        for l in (Q(0),Q(19,40)):
            each = max([0]+[(4*l0-18+l*(2*l0-10))/l0
                       for l0 in range(1,i+1) if i>=6])
            off = (132-4-18)+l*(203-4-10)
            spare = saving+10*l*cover/9-i*(off+each*203)
            require(spare>0,i,l,spare)
            worst = min(worst,spare)
    require(comb(21,2)>199)
    print("Rich orders 4..20, least spare",worst)


def rays():
    # Two inward rays see different first rows. A missing ray is
    # allowed to carry one demand, even if it has no actual triangle.
    for f in (0,1,2):
        for t in range(9-f):
            h = f*t+(f<2)*min(t,2)
            for r in range(9-f-t):
                left = 9-Q(9,8)*t-Q(9,10)*r
                require(left+Q(9,40)*t>=Q(3,10)*h)
                require(left+Q(9,232)*t>=Q(9,58)*h)
        for s in range(10-f):
            for l in range(s+1):
                h = f*l+(f<2)*min(l,2)
                require(9-s+Q(11,35)*l>=Q(3,10)*h)
                require(9-s+Q(s,37)>=Q(9,74)*h)
    for a,b,c in ((Q(3,8),Q(11,35),Q(3,5)),
                  (Q(1811,8584),Q(1,37),Q(297,1073))):
        require(80*(c-a-b)<=5)
    require(3*400==8*150 and 11*400<=35*126)
    require(1811*400>=84*8584 and 400<=11*37)
    print("Internal and exterior local demand capacities OK")


if __name__=="__main__":
    labels()
    rich()
    rays()
