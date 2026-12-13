"""Integer profiles and closed scalar intervals for 180-191, small cubics.

Pass --write to regenerate the CSV and the Lean data. No point set,
matroid or ordering is enumerated. Only class sizes and integer counts
on paths and their co-assignment graph enter the short profiles.
"""
import argparse
from collections import defaultdict
from functools import cache
from math import isqrt
from pathlib import Path

from blend_data import allowed, ceil, figures, output, profiles, tops
from check_contact import endpoint
from check_six import cycles, require
from five_labels import FEES

ROOT = Path(__file__).resolve().parent
TABLE = ROOT / "five_180.csv"
LEAN = ROOT / "orchard_five_data.lean"
GROUPS = [
    (180, 181, [51, 56, 63, 70, 76, 81, 86, 90, 93, 95, 97, 99, 101, 103, 106, 109, 111, 113, 114]),
    (182, 182, [55, 63, 71, 78, 84, 89, 93, 96, 99, 103, 107, 110, 113, 114]),
    (183, 185, [59, 69, 78, 86, 92, 96, 101, 107, 111, 114]),
    (186, 191, [62, 72, 81, 88, 94, 98, 105, 111, 114]),
]


@cache
def grid(n, whole):
    return (endpoint if whole else cycles)(n)


@cache
def pair(a, j, whole):
    return max((z for n in range(10, a//2+1) for i, z in grid(n, whole).items()
                if i <= j), default=0) // 6 * 6


def stats():
    mesh = profiles()
    out = {}
    pair_rate = 0
    for a in range(25, 115):
        r, e, d = mesh[a]
        if a % 2 == 0:
            pair_rate = max(pair_rate, max(ceil(500*z, j) for j, z in grid(a//2, False).items()))
        if a >= 98:
            r = min(r, max(FEES["padded", a][0], FEES["circle", 102][0], pair_rate))
            e = min(e, (r-9000)*d//(r+2000))
        out[a] = (max(4500, r), e, d)
    return out


STATS = stats()


@cache
def split(a, j, whole):
    # Upper bound on any number of classes using at most j chains.
    if j < 3:
        return 0
    return max(6*((j*j+3)//12), pair(a, j, whole),
               max((split(a, j-i, whole)+split(a, i, whole)
                    for i in range(3, j//2+1)), default=0))


@cache
def joint(a, j):
    # Mark the class containing a vertex of maximum degree. A one-colour
    # count t in a nonpair class with h chains bounds the degree by h-t.
    # The other two colours are relaxed to equal real sizes.
    scores = [0]*j
    for h in range(1, j+1):
        other = split(a, j-h, False)
        scores[h-1] = max(scores[h-1], pair(a, h, False)+other)
        for t in range(1, h+1):
            z = 3*(2*t*h-3*t*t+1) if 3*t <= h else h*h+3
            scores[h-t] = max(scores[h-t], 6*(z//12)+other)
    return [(d, w) for d, w in enumerate(scores) if w > max(scores[d+1:], default=-1)]


@cache
def atoms(a):
    # Coordinates are 18j-w, c-9j, twice the pure charge.
    # For lambda <= .55 and mu >= 0 discard nonpositive contributions.
    r, e, _ = STATS[a]
    require(25 <= a <= 41 and r <= 9000 and e == 0)
    B = 27*(a-9)
    points = {(0, 0, 0)}
    for j in range(1, B//9):
        u = split(a, j, True)
        w0 = r*j//3000*6
        c0 = min(B, (a-3)*j, B-9*(a-j), 18*(a-9)+u//3)
        if 20*(18*j-w0) >= 11*(c0-9*j):
            continue
        for degree, limit in reversed(joint(a, j)):
            w = min(w0, limit)
            if 20*(18*j-w) >= 11*(c0-9*j):
                continue
            for outside in range(j+1):
                inside = j-outside
                repeated = max(0, inside-9)
                b = min(a-1, j-1-repeated)
                d = min(b, degree)
                total_degree = inside*d-repeated*max(0, 2*d-b)
                c = min(c0, (a-3)*inside+18*outside,
                        9*(a-9+outside)+total_degree)//2*2
                if 20*(18*j-w) >= 11*(c-9*j):
                    continue
                t = max(0, 2*(w-B), 2*(w-27*outside), w-21*outside,
                        ceil(2*(w*a-B*j), a))
                points.add((18*j-w, c-9*j, t))
            if w >= w0:
                break
    kept = []
    for x, y, t in sorted(points, key=lambda q: (q[0], -q[1], q[2])):
        if not any(Y >= y and T <= t for _, Y, T in kept):
            kept.append((x, y, t))
    return kept


def dual(a, all_columns, l, u):
    r, e, d = STATS[a]
    if not all_columns:
        d = 27*(a-9)
    p = 18000+9*l+(u if all_columns else 0)
    mu = 0 if all_columns else u
    q = 1000*r-500*p
    if q <= 0:
        free = min(l, (-q)//(500*(a-3)))
        if mu > 0:
            v = 10500*(a-3)-(a-21)*r
            if v > 0:
                free = max(free, min(l, 21*mu//(2*(a-21)), (-21*q)//v))
        return ceil((l-free)*d, 1000)
    if q <= mu*r:
        return ceil((l*r+q)*d, 1000*r)
    return ceil((l+mu)*d*(r-9000)+(q-mu*r)*e, 1000*(r-9000))


@cache
def cap(a, all_columns, l, u):
    if all_columns:
        return dual(a, True, l, u)
    if a < 42:
        return max(ceil(2*l*y-u*t, 2000)-x for x, y, t in atoms(a))
    # Split at j=a, keeping the cost of each unused pivot.
    result = dual(a, False, l, u)
    b, v = 27*(a-9), (1000-u)*STATS[a][0]-9000000
    if v <= 4500*l:
        result = min(result, ceil(500*(l+u)*b-4500*l*a+max(v*a, -500*u*b), 500000))
    return result


@cache
def demand(n, m, l, u):
    q, h, j, mk, k = figures(n, m)
    if not m:
        return (9000*h+9*l*(n*(n-1)-j)-u*j)//9000
    r, e, _ = STATS[m]
    extra = max(0, (1000-u)*r-500*(18000+9*l+4*u))
    primary = ceil(extra*e, 1000*(r-9000))
    return (1000*h+l*(3*mk-j-q+4)-u*k)//1000-primary


def prices(m, M):
    if not m:
        return [(l, 0) for l in range(0, 351, 5)]+[(0, u) for u in range(500, 4001, 500)]
    r = STATS[M][0]
    return [(l, u) for l in range(0, 551, 10)
            for u in sorted({0, 350, max(0, ceil(1000*r-500*(18000+9*l), r+2000))})]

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
    intro = """import triples.orchard_blend_cost

/- Generated by five_data.py, in integer units. -/
namespace OrchardFive
open OrchardBlend (Block Size)

structure Atom where
  loss : Int
  gain : Int
  paid : Int

"""
    def item(row):
        return "⟨"+",".join(map(str,row))+"⟩"

    def listing(rows):
        return "[\n  "+",\n  ".join(rows)+"]\n\n"

    blocks = defaultdict(list)
    for row in out:
        blocks[row[:5]].append(item(row[5:]))
    body = intro+"def sizes : List Size := "+listing([item((a, *v)) for a, v in STATS.items()])
    body += "def atoms : Int → List Atom\n"
    for a in range(25, 42):
        if len(atoms(a)) > 1:
            body += f"  | {a} => ["+",".join(map(item, atoms(a)))+"]\n"
    body += "  | _ => [⟨0,0,0⟩]\n\n"
    return body+"def blocks : List Block := "+listing([
        item((*key, "["+",".join(s)+"]")) for key, s in blocks.items()])+"end OrchardFive\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = generate()
    header = "first_n,last_n,first_m,last_m,top,left,right,lambda,mu,demand\n"
    output(TABLE, header+"".join(",".join(map(str, v))+"\n" for v in result), args.write)
    output(LEAN, render(result), args.write)
    print("PASS", len({v[:5] for v in result}), "blocks", len(result),
          "intervals", sum(len(atoms(a)) for a in range(25, 42)), "short vertices")
