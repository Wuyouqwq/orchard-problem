"""An exact audit of just 192..203, independent of the price generator.

Solve the four-variable upper bounds by intersections of planes. Compare
the unscaled quadratics over real intervals using rational arithmetic.
Allow all partitions of the path count, and all hole counts individually.
"""
import argparse
from collections import Counter,defaultdict
import csv
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
RATE = [4429,4715,5000,5250,5520,5778,6112,6334,6637,6910,7200,7500,
        7784,8077,8385,8652,8934]


def must(ok,*args):
    if not ok:
        raise ArithmeticError(args)


def read(file):
    with (ROOT/file).open(encoding="ascii") as f:
        return [tuple(map(int,row)) for row in list(csv.reader(f))[1:]]


def statistics():
    rate = {a:Q(RATE[a-25],500) for a in range(25,42)}
    fee = {a:0 for a in range(25,125)}
    for a,g,j,w in read("curves_mesh.csv"):
        if a>=125 or not j:
            continue
        must(not g and j>0 and w>0)
        rate[a] = max(rate.get(a,Q(18)),Q(w,j))
        fee[a] = max(fee[a],w-18*j)
    must(set(rate)==set(fee))
    for a in range(42,125):
        must(rate[a]>18 and fee[a]>0)
    return rate,fee


R,E = statistics()


def det(m):
    if len(m)==2:
        (a,b),(c,d) = m
        return a*d-b*c
    return sum((-1)**i*s*det([v[:i]+v[i+1:] for v in m[1:]])
               for i,s in enumerate(m[0]) if s)


def dot(v,w):
    return sum(a*b for a,b in zip(v,w))


@cache
def vertices(a,mixed):
    # w,j,c,t >= 0. A recession direction has c=0 and w<=18j,
    # so no nonnegative price here can grow on one.
    r = R[a]
    whole = a*(a-3)+6
    if a>=42:
        whole = max(whole-i*(a-i-12)-max(0,4*a-30-34*i-2*i*i) for i in range(9))
    d = 27*(a-9) if mixed else whole
    planes = [(-1,0,0,0,0),(0,-1,0,0,0),(0,0,-1,0,0),(0,0,0,-1,0),
              (r.denominator,-r.numerator,0,0,0),(1,-18,0,0,E[a]),
              (0,0,1,0,d),(0,3-a,1,0,0),(1,0,0,-1,d)]
    if mixed:
        planes.append((a-21,21*(3-a),21,-2*(a-21),0))
    out = set()
    for sub in combinations(planes,4):
        den = det([v[:4] for v in sub])
        if not den:
            continue
        z = tuple(det([v[:i]+v[4:]+v[i+1:4] for v in sub]) for i in range(4))
        if den<0:
            z,den = tuple(-j for j in z),-den
        if all(dot(z,p)<=den*p[4] for p in planes):
            out.add(tuple(Q(i,den) for i in z))
    must((0,0,0,0) in out)
    return out


@cache
def cost(a,mixed,l,u):
    p = 18+10*l+(0 if mixed else u)
    return max(dot((1,-p,l,-u if mixed else 0),v) for v in vertices(a,mixed))


def principal(m,l,u):
    if m==0:
        return Q(0)
    # The two lines w=rj and w=18j+E meet at this many chains.
    j = E[m]/(R[m]-18)
    return max(Q(0),(1-u)*R[m]*j-(18+10*l+4*u)*j)


def accounts(n,m):
    k = n-m
    q = n-2*(n%3==0)
    h = n*(n-1)-173*q+1268
    K = m*(m-1)+q-4-k*(m-k+1)
    return k,q,h,K,82*q-601


def check_band(key,parts):
    n,N,m,M,top = key
    mixed = m>0
    delta = 9 if mixed else 0
    lam = Q(9*(m-9),m) if m else Q(9)
    k = N-m
    start,count = Q(0),0
    least = Q(10**10)
    for i,j,l,u,d in parts:
        lo,hi,l,u = (Q(x,1000) for x in (i,j,l,u))
        must(lo==start and lo<hi and d>0 and 0<=l<=Q(19,40) and u>=0,key,lo)
        start = hi
        for a in range(25,top+1):
            v = cost(a,mixed,l,u)
            if not v:
                continue
            must(hi<a,key,hi,a)
            # d (a-t)^2 - v (a-9) (k - (t-delta)^2 / lam).
            # Check both endpoints and the actual minimizer.
            c = v*(a-9)
            center = (lam*d*a+c*delta)/(lam*d+c)
            for t in (lo,hi,max(lo,min(hi,center))):
                gap = d*(a-t)**2-c*(k-(t-delta)**2/lam)
                must(gap>0,key,a,l,u,t,gap)
                least = min(least,gap)
            count += 1
    must(start>=delta and (start-delta)**2>=lam*k,key,start)
    return count,least


def payment(n,m,key,parts):
    i,j,low,high,top = key
    k,q,h,K,J = accounts(n,m)
    size = min(m,(J-m*k)//(m-9)) if low else m
    must(size<=top and (not low or 9*j<low**2),n,m,key)
    for _,_,l,u,d in parts:
        l,u = Q(l,1000),Q(u,1000)
        if low:
            target = h+l*(3*(m*k-q+4)-Q(10,9)*(J-2*(q-4)))-u*K-principal(m,l,u)
        else:
            target = h+l*(n*(n-1)-Q(10*J-2*(q-4),9))-u*Q(J,9)
        must(target>=d,n,m,key,l,u,d,target)

@cache
def supports(m):
    # Work with the common padding, including sizes 125,126,127.
    a = max(m,128)
    N = a//2
    I = 3*N*(N-33)+270
    r = (414*(a+4)-3675+49)//50
    t = (414*max(130,a-4)-3675+49)//50
    j = range(320)
    best = [0]*len(j)
    for pair,other in ((0,r),(885,t),((33*N-39)//2,900 if a<=163 else 960)):
        rest = [0]
        for b in j[1:]:
            rest.append(max(rest[b-i]+min((i*i+3)//2,other*i//15,30*i+I)
                            for i in range(1,b+1)))
        one = [min(2*i*i//3,pair*i//15,30*i+I) for i in j]
        for b in j:
            best[b] = max(best[b],max(rest[b-i]+one[i] for i in range(b+1)))
    return best


def support(n,m,counts):
    k,q,_,K,J = accounts(n,m)
    f = q-4
    U = k*(m-k+1)
    A = U-f
    B = k*(k-1)
    must(A>=0)
    # Direct payment, in single-system units. At given t use the
    # full feasible maximum of R before paying for pure triples.
    d = 99*(m-99)-1
    t = max(0,d+1-m-A) if m>=148 and k<=45 else 0
    R0 = min(Q(2*f),Q(2*t,3))
    outside = t-3*R0/2
    extra = max(Q(3*A,8)-Q(63*B,200),Q(21*A,100)-Q(11*B,400))
    cash = 80*(J-m*k-extra)-90*U+10*f-85*(R0+outside)
    # Rising t loses at least 170/3 cash, versus 24 for one direction.
    cap = cash//720
    data = supports(m)
    must(0<=cap<len(data),n,m,t,cap)
    margin = min(K-t-data[b]-(cash-720*b)/24 for b in range(cap+1))
    must(margin>0,n,m,t,margin)
    counts["support"] += 1
    if t:
        counts["translations"] += 1
        g = min(2*f,(2*(d-m-U)+2*f)//3)
        M = m-100
        must(0<2*M<m-8 and 0<=g<7*(m-9-d//m-k) and d<(m-6)*(m-12))
        for x in range(M+1,m-8):
            y = m-x
            must(x*y>d or (x-2*k-2)*y>g,n,m,x)
            counts["losses"] += 1
        for s in range(7):
            u,l = m-s,k+s
            limit = (6*(d-2*s*(u-s))+4*u*M)//(9*(u-M))
            must(limit>0)
            for r in range(limit+1):
                value = u*l-l*l-9*u-3*l+13+r*(2*u-2*r-3*l-3)
                must(value>0,n,m,s,r,value)
                counts["holes"] += 1
    return margin


def run(write=False):
    bands = defaultdict(list)
    for row in read("blend_192.csv"):
        bands[row[:5]].append(row[5:])
    checked = {key:check_band(key,parts) for key,parts in bands.items()}
    must(len(bands)==24 and sum(map(len,bands.values()))==80)
    print("Distinct positive quadratics",sum(x for x,_ in checked.values()),
          "least unscaled gap",min(y for _,y in checked.values()))
    totals = Counter()
    costs = []
    out = ["n,result,cases,quadratics,minimum_demand,support,translations,losses,holes,minimum_support"]
    for n in range(192,204):
        q = n-2*(n%3==0)
        must(comb(21,2)>q-4)
        conic = max(a for a in range(n+1) if a*(a-1)<=a*(n-a)+2*n)
        must(max(60,20+conic)<n-7 and n>=36)
        for a in range(110,169):
            x = n-a
            must(a*x-x*x-9*a-3*x+13>0,n,a)
        use = {key for key in bands if key[0]<=n<=key[1]}
        d = min(v[-1] for key in use for v in bands[key])
        count = Counter()
        count["quadratics"] = sum(checked[key][0] for key in use)
        margins = []
        for m in range(n+1):
            k = n-m
            if m<=124:
                key, = [key for key in use if key[2]<=m<=key[3]]
                payment(n,m,key,bands[key])
                count["blend"] += 1
            elif k==0:
                count["smooth"] += 1
            elif m>=161 and 64*(k+4)<=15*(m-4):
                count["uniform"] += 1
            else:
                must(m<=168)
                margins.append(support(n,m,count))
            count["cases"] += 1
        totals.update(count)
        costs.append((min(margins),n))
        out.append(",".join(map(str,(n,"PASS",n+1,count["quadratics"],d,
                   count["support"],count["translations"],count["losses"],
                   count["holes"],min(margins)))))
    line = "\n".join(out)+"\n"
    report = ROOT / "every-blend-n.csv"
    if write:
        report.write_text(line,encoding="ascii",newline="\n")
    else:
        must(line==report.read_text(encoding="ascii"),"stale report")
    print("Totals",dict(totals))
    print("Least support slack",*min(costs))
    print("PASS 192 through 203")


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    run(p.parse_args().write)
