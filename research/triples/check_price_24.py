"""Check the new per-class prices for 207..209 in both flow directions.

Only the new prices and smaller support limits are replayed. The established
rank rates on 130..185 and the quadratic bounds are separate inputs.
"""
from collections import Counter
import os

for name in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[name] = "1"

from check_ranked import S, L, models, cycles, require
from audit_ranked import blocks, arc, cycles as reverse_cycles, cost as reverse_cost

EARLY = {125:3890, 127:4090, 128:4250, 129:4340, 130:4470}


def price24(a):
    h = a//2
    return 3*h*(h-31)+288


def forward(rows, price):
    total = 6*S*len(rows)
    return total - L.allocate(rows, price, total, ("new class prices",))


def report(reverse):
    cost = reverse_cost if reverse else forward
    groups = blocks if reverse else models
    complete = reverse_cycles if reverse else cycles
    count = Counter()
    max24 = Counter()
    old = Counter()

    def charge(rows, p, lim, case):
        amount = cost(rows, S*p)
        count[p] += 1
        require(amount <= S*lim, "price", p, case, amount, lim)
        return (amount+S-1)//S

    for n in range(13,120):
        single = arc(n) if reverse else (
            [(6, i, j, k) for _, i, j, k in L.arc(n, r)] for r in range(3))
        for rows in single:
            max24["single"] = max(max24["single"], charge(rows, 24, price24(131), ("single",n)))
            if n <= 112:
                old["single"] = max(old["single"], charge(rows, 38, EARLY[125], ("single",n)))
                charge(rows, 65, 0, ("single",n))
            if n <= 108:
                charge(rows, 59, 0, ("single",n))

    for n in range(12,86):
        count["pairs"] += 1
        for j, w in complete(n).items():
            if n <= 43:
                require(w <= 44*j, "small pair at 38", n,j,w)
            if n <= 55:
                require(w <= 56*j, "small folded pair", n,j,w)
            if n <= 56:
                require(w <= 57*j, "small pair at 24", n,j,w)
            if n <= 68:
                require(w-59*j <= 1700, "large folded pair", n,j,w)
                old["folded"] = max(old["folded"], w-59*j)
            if 2*n <= 125:
                require(w <= 65*j, "first rate", n,j,w)
            for a,lim in EARLY.items():
                if 2*n <= a:
                    require(w-38*j <= lim, "early pair", n,j,w,a)
                    old[a] = max(old[a], w-38*j)
            a=max(131,2*n)
            require(w-24*j <= price24(a), "at 24", n,j,w,a)
            max24["pair minus quadratic"] = max(max24["pair minus quadratic"], w-24*j-3*(a//2)*(a//2-31))

    for a in (108,*EARLY):
        for name, key, rows in groups(a):
            if a == 108:
                charge(rows,59,0,(a,name,key))
            else:
                old[a] = max(old[a],charge(rows,38,EARLY[a],(a,name,key)))
                if a == 125:
                    charge(rows,65,0,(a,name,key))

    for a in range(131,171):
        for name,key,rows in groups(a):
            v = charge(rows,24,price24(a),(a,name,key))
            max24["incomplete minus quadratic"] = max(
                max24["incomplete minus quadratic"], v-3*(a//2)*(a//2-31))
        if a in (131,140,150,160,170):
            print("reverse" if reverse else "forward", "through", a, dict(count), flush=True)
    print("old and new allowances", dict(old), dict(max24), flush=True)
    return count,old,max24


if __name__ == "__main__":
    require(report(False) == report(True), "the two price reports disagree")
    print("PASS the additional single-class allowances")
