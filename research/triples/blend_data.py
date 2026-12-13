"""Integer certificate construction for the two simultaneous estimates.

The inputs from the label allocations are the old mesh vertices and the
new short rates. Only integers are used, including the search for each
right endpoint. Run with --write to replace the two generated files.
"""
import argparse
from collections import defaultdict
import csv
from functools import cache
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TAB = ROOT / "blend_192.csv"
SRC = ROOT / "orchard_blend_data.lean"
SHORT = (4429,4715,5000,5250,5520,5778,6112,6334,6637,6910,7200,7500,
         7784,8077,8385,8652,8934)
# Each endpoint ends a block of possible largest sizes. The first block
# keeps every curve. Other blocks remove one curve of at least the left size.
GROUPS = [(192,194,[71,77,86,95,104,110,115,120,122,123,124]),
          (195,197,[75,87,96,107,116,122,124]),
          (198,203,[79,93,103,115,123,124])]


def ceil(x,y):
    if y <= 0:
        raise ValueError((x,y))
    return -(-x//y)


def profiles():
    data = defaultdict(list)
    with (ROOT / "curves_mesh.csv").open(encoding="ascii") as f:
        for row in list(csv.reader(f))[1:]:
            a,g,j,w = map(int,row)
            if g or j<0 or w<0 or w>0 and not j:
                raise ValueError(row)
            if j:
                data[a].append((j,w))
    out = {}
    for a in range(25,125):
        limit = a*(a-3)+6
        if a<42:
            out[a] = SHORT[a-25],0,limit
        else:
            limit -= min(r*(a-r-12)+max(0,4*a-30-36*r-2*r*(r-1)) for r in range(9))
            out[a] = (max(ceil(500*w,j) for j,w in data[a]),
                      max(w-18*j for j,w in data[a]),limit)
    return out


STATS = profiles()


@cache
def cap(a,whole,l,u):
    # A secondary curve. The slopes have units of 1/500, the two
    # prices of 1/1000. On an unremoved block u prices the path count.
    r,e,d = STATS[a]
    if not whole:
        d = 27*(a-9)
    p = 18000+10*l+(u if whole else 0)
    mu = 0 if whole else u
    q = 1000*r-500*p
    if q<=0:
        free = min(l,(-q)//(500*(a-3)))
        if mu>0:
            v = 10500*(a-3)-(a-21)*r
            if v>0:
                free = max(free,min(l,21*mu//(2*(a-21)),(-21*q)//v))
        return ceil((l-free)*d,1000)
    if q<=mu*r:
        return ceil((l*r+q)*d,1000*r)
    return ceil((l+mu)*d*(r-9000)+(q-mu*r)*e,1000*(r-9000))


def figures(n,m):
    q = n-2*(n%3==0)
    h = n*n-174*n+1268+173*(n-q)
    j = 82*q-601
    return q,h,j,m*(n-m),n*n-3*m*(n-m)-4-(n-q)


@cache
def demand(n,m,l,u):
    q,h,j,mk,k = figures(n,m)
    if not m:
        return (9000*h+l*(9*n*(n-1)-10*j+2*(q-4))-u*j)//9000
    r,e,_ = STATS[m]
    extra = max(0,(1000-u)*r-500*(18000+10*l+4*u))
    primary = 1000*ceil(extra*e,1000*(r-9000))
    return (9000*h+l*(27*(mk-q+4)-10*(j-2*(q-4)))-9*(u*k+primary))//9000


def tops(n,m):
    _,_,j,mk,_ = figures(n,m)
    return min(m,(j-mk)//(m-9))


def allowed(N,m,a,d,v,left,right):
    if not v:
        return True
    width,part,shift = (m,m-9,9000) if m else (1,1,0)
    D = width*part
    x = width*(1000*a-shift)
    low,high = width*(left-shift),width*(right-shift)
    q = 9*part*d
    c = width*(a-9)*v
    z = 9000000*D*(N-m)
    if high>=x or 9000000*D*c>9*part*(2*N-45)*(x-high)**2:
        return False
    if q*x<=(q+c)*low:
        return q*(x-low)**2>c*(z-low**2)
    if q*x>=(q+c)*high:
        return q*(x-high)**2>c*(z-high**2)
    return z*(q+c)<q*x*x


def prices(m,M):
    if not m:
        return [(l,0) for l in range(0,601,25)]+[(0,u) for u in (1500,2000,2500,3000)]
    r = STATS[M][0]
    for_use = []
    for l in range(0,601,25):
        u = ceil(1000*r-500*(18000+10*l),10*(r+2000))*10
        for v in sorted({0,200,300,400,u}):
            for_use.append((l,v))
    return for_use

def tile(n,N,m,M):
    width,part,offset = (m,m-9,9000) if m else (1,1,0)
    # Smallest grid endpoint beyond the possible fixed point.
    upper = offset+ceil(isqrt(9000000*width*part*(N-m)-1)+1,width)
    cases = [(k,a) for k in range(n,N+1) for a in (range(m,M+1) if m else [0])]
    top = max(tops(k,a) for k,a in cases) if m else M
    choices = []
    for l,u in prices(m,M):
        need = min(demand(k,a,l,u) for k,a in cases)
        if need<=0:
            continue
        z = [(a,cap(a,not m,l,u)) for a in range(25,top+1)]
        choices.append((l,u,need,[(a,v) for a,v in z if v>0]))
    left = 0
    while left<upper:
        best = None
        for l,u,need,z in choices:
            def good(x):
                return all(allowed(N,m,a,need,v,left,x) for a,v in z)
            prev = left if best is None else best[0]
            if prev==upper or not good(prev+1):
                continue
            x,y = prev+1,upper+1
            while x+1<y:
                mid = (x+y)//2
                if good(mid):
                    x = mid
                else:
                    y = mid
            best = x,l,u,need
        if best is None:
            raise ArithmeticError((n,N,m,M,top,left,upper))
        right,l,u,need = best
        yield n,N,m,M,top,left,right,l,u,need
        left = right


def generate():
    out = []
    for n,N,ends in GROUPS:
        m = 0
        for M in ends:
            out.extend(tile(n,N,m,M))
            m = M+1
    return out


def render(out):
    intro = """import triples.orchard_reduction

/- Generated by blend_data.py. Every price and endpoint is integral. -/
namespace OrchardBlend

structure Size where
  a : Int
  r : Int
  e : Int
  d : Int

structure Slice where
  lo : Int
  hi : Int
  l : Int
  u : Int
  need : Int

structure Block where
  first : Int
  last : Int
  low : Int
  high : Int
  top : Int
  rows : List Slice

"""
    def item(row):
        return "⟨"+",".join(map(str,row))+"⟩"

    blocks = defaultdict(list)
    for row in out:
        blocks[row[:5]].append(item(row[5:]))
    def listing(rows):
        return "[\n  "+",\n  ".join(rows)+"]\n\n"

    body = intro+"def sizes : List Size := "+listing([item((a,*v)) for a,v in STATS.items()])
    return body+"def blocks : List Block := "+listing([
        item((*key,"["+",".join(s)+"]")) for key,s in blocks.items()])+"end OrchardBlend\n"


def output(p,s,write):
    if write:
        p.write_text(s,encoding="utf-8",newline="\n")
    elif p.read_text(encoding="utf-8")!=s:
        raise ValueError("stale file "+p.name)


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args = p.parse_args()
    out = generate()
    header = "first_n,last_n,first_m,last_m,top,left,right,lambda,mu,demand\n"
    output(TAB,header+"".join(",".join(map(str,v))+"\n" for v in out),args.write)
    output(SRC,render(out),args.write)
    print("Integer blend",len({v[:5] for v in out}),"blocks",len(out),"closed intervals")
