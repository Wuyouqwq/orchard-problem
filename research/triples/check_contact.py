"""Local endpoint and rank prices for 204..206. See contacts.md.

The supplied rows are integer labels. They never specify point sets.
There are two independent orientations of the allocation problem.
"""
from collections import Counter
from functools import cache
import os

for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[name] = "1"

from check_ranked import S, L, models, cycles, require
from audit_ranked import blocks, arc, cycles as reverse_cycles, cost as reverse_cost


@cache
def endpoint(n):
    result = Counter()

    def boundary(t):
        return 2 if 0 < t < n else 0

    for s in range(1,n+1):
        for w in range(s+1):
            t = s-w
            one = max(s*s-u*u-(t-u)**2-3*w-boundary(u)-boundary(t-u)
                      for u in range(1+t//2)) + min(s,2)*(n-s)
            two = (s*s-(t*t+1)//2-w-w*max(0,2+s-n)
                   -max(0,boundary(w)-w*(n-s)))
            for r in range(1,n+1):
                cap = r*(n-3) if n%2 else min(r*(n-2),r*(n-4)+n)
                result[r+s+w] = max(result[r+s+w],3*min(cap,one,two,r*(s+w)))
    return result


@cache
def reverse_endpoint(n):
    """Same estimate using the labels of single users and total occurrences."""
    result = Counter()
    # A grid reflection forbids one central and two neighbouring offsets.
    limits = sorted((n-sum((2*q-a)%n in (0,1,n-1) for q in range(n))
                     for a in range(n)),reverse=True)
    total = [0]
    for count in limits:
        total.append(total[-1]+count)
    for users in range(n,0,-1):
        holes = n-users
        for single in range(users+1):
            rep = users-single
            candidates = users*(users-1) - single*(single-1)
            color = 2*(single//2)*(single-single//2)
            extra = rep*max(0,2-holes) + max(0,2*min(rep,n-rep,1)-rep*holes)
            direct = candidates+color-extra
            def pay(size):
                return size*size+2*min(size,n-size,1)
            loss = min(pay(i)+pay(single-i) for i in range(single+1))
            pairs = min(direct,users**2-3*rep+holes*min(users,2)-loss)
            for r in range(1,n+1):
                j = r+users+rep
                result[j] = max(result[j],3*min(pairs,total[r],r*(users+rep)))
    return result


def grids():
    worst = Counter()
    for n in range(12,86):
        values = endpoint(n)
        require(values==reverse_endpoint(n),"cyclic labels",n)
        for i,u in values.items():
            require(3*u<=2*i*i,"pair square",n,i)
            if n<=42:require(u<=45*i,"small",n,i)
            if n<=55:require(u<=59*i,"through 55",n,i)
            if n<=63:require(15*u<=1013*i,"through 63",n,i)
            if n>=56:require(15*u<=((33*n-39)//2)*i,"linear",n,i)
            if n<=66:require(u<=60*i+1900,"intermediate",n,i)
            t = max(64,n)
            d = u-30*i-3*t*(t-33)
            require(d<=270,"at 30",n,i,d)
            if n<=63:require(d<=240,"128 short pair",n,i,d)
            worst[30] = max(worst[30],d)
            if n<=66:worst[60] = max(worst[60],u-60*i)
        if n<=59:
            for i,w in cycles(n).items():
                require(w<=61*i and w<=38*i+3170,"first pair",n,i)
    print("cyclic order checks",74,"maximum above the quadratic at 30",worst[30],
          "maximum allowance at 60",worst[60],flush=True)


def big(m):
    t=m//2
    return 3*t*(t-33)+(240 if m==128 else 270)


def first_prices(a):
    # Units are hundredths of a direction. The same bounds at smaller
    # incomplete sizes follow by padding in the ordinary ranked model.
    if a==91:yield 5100,0
    if a==111:yield 6000,0
    if a==119:
        yield 6100,0
        yield 3800,3170
    if a==123:yield 6400,0
    if a==134:yield 6895,0
    if 132<=a<=174:yield 3000,big(a-4)


def initial_circles(a):
    if a<=69:yield 5100,0
    if a<=91:yield 6000,0
    if a<=109:
        yield 6100,0
        yield 3800,3170
    if a<=115:
        yield 3000,big(128)
        yield 6400,0


def circle_rows(a,reverse):
    if reverse:return arc(a)
    return ([(6,i,j,k) for _,i,j,k in L.arc(a,t)] for t in range(3))


def allocate(rows, p, I, reverse, info):
    price = S*p//100
    if reverse:
        result = reverse_cost(rows,price)
    else:
        total=6*S*len(rows)
        result=total-L.allocate(rows,price,total,info)
    require(result<=I*S,"allocation",info,p,result,I*S)
    return (result+S-1)//S


def ranks(reverse):
    counts, peaks = Counter(), Counter()
    for a in range(13,116):
        for rows in circle_rows(a,reverse):
            for p,I in initial_circles(a):
                amount=allocate(rows,p,I,reverse,("single",a))
                counts[p]+=1
                peaks["single",p]=max(peaks["single",p],amount)
    for a in (91,111,119,123,*range(132,175)):
        for name,key,rows in (blocks if reverse else models)(a):
            for p,I in first_prices(a):
                amount=allocate(rows,p,I,reverse,(a,name,key))
                counts[p]+=1
                peaks["rank",p]=max(peaks["rank",p],amount)
        if a in (123,140,155,174):
            print("reverse" if reverse else "forward",a,dict(counts),flush=True)
    print("largest allowances",dict(peaks),flush=True)
    return counts,peaks


if __name__=="__main__":
    grids()
    require(ranks(False)==ranks(True),"inconsistent rank results")
    print("PASS the new endpoint and support prices")
