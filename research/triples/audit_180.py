"""Independent checks on the 180-191 extension, without interval search.

Read the emitted integer profiles. Use increasing chains on an actual
rectangle of labels for the co-assignment calculation, solve the other
linear bounds by intersections, and test the quadratics at their real
minima. Split the large support from the smallest class size upwards.
"""
import argparse
from collections import Counter, defaultdict
import csv
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path
import re

from audit_192 import accounts, det, dot, must, read, statistics
from audit_282 import cycles
from check_contact import reverse_endpoint

ROOT = Path(__file__).resolve().parent


def fees():
    out = {}
    with (ROOT/"five_fees.csv").open(encoding="ascii") as f:
        for name, n, rate, extra in list(csv.reader(f))[1:]:
            out[name, int(n)] = Q(int(rate), 500), int(extra)
    return out


LABELS = fees()


@cache
def pair(size, full):
    fn = reverse_endpoint if full else cycles
    return fn(size)


def printed(file, section):
    body = (ROOT/file).read_text(encoding="utf8").split(section, 1)[1]
    return {int(a): [tuple(map(int, v)) for v in re.findall(r"⟨(\d+),(\d+),(\d+)⟩", line)]
            for a, line in re.findall(r"^  \| (\d+) => \[(.*)\]$", body, re.M)}


SHORT = printed("orchard_five_data.lean", "def atoms")
CAPS = printed("orchard_bridge_data.lean", "def support")


def sizes():
    rates, fees0 = statistics()
    text = (ROOT/"orchard_five_data.lean").read_text(encoding="utf8").split("def atoms")[0]
    data = [tuple(map(int, row)) for row in re.findall(r"⟨(\d+),(\d+),(\d+),(\d+)⟩", text)]
    must([z[0] for z in data] == list(range(25, 115)))
    out = {}
    for a, r, e, d in data:
        top = a*(a-3)+6
        if a >= 42:
            top = max(top-i*(a-i-12)-max(0, 4*a-30-34*i-2*i*i) for i in range(9))
        p = max(Q(9), rates[a])
        if a >= 98:
            pair_bound = max(Q(w, j) for n in range(10, a//2+1)
                             for j, w in pair(n, False).items())
            p = min(p, max(LABELS["padded", a][0], LABELS["circle", 102][0], pair_bound))
        R = Q(r, 500)
        must(d == top and R >= p and (a >= 42 or R <= 18))
        must(e >= fees0[a] or (R > 18 and e+1 > top*(R-18)/(R+4)), a)
        out[a] = (R, e, d)
    return out


STATS = sizes()


@cache
def triangle(h, degree):
    # A colour used by a vertex of degree >= degree has <= h-degree members.
    # Enumerate the three cardinalities, with unused labels padded.
    best = 0
    for r in range(1, min(h//3, h-degree)+1):
        for s in range(r, (h-r)//2+1):
            t = h-r-s
            allowed = sum(min(t, r+s-1-2*i) for i in range(r))
            best = max(best, 6*allowed)
    return best


def close(values):
    # Sizes first, unlike the generator which fixes the total first.
    result = [0]*len(values)
    for i, v in enumerate(values):
        if i:
            for j in range(i, len(result)):
                result[j] = max(result[j], result[j-i]+v)
    return result


@cache
def pairs(a, full, N):
    z = [0]*(N+1)
    for n in range(a//2, 9, -1):
        for j, v in pair(n, full).items():
            if j <= N:
                z[j] = max(z[j], v-v%6)
    for j in range(1, N+1):
        z[j] = max(z[j], z[j-1])
    return z


def degrees(a):
    # For each lower bound on the maximum degree, allow one marked
    # class and an arbitrary multiset of unmarked classes.
    N = 3*(a-9)-1
    v = pairs(a, False, N)
    whole = pairs(a, True, N)
    tail = close([max(v[j], triangle(j, 0)) for j in range(N+1)])
    contact = close([max(whole[j], triangle(j, 0)) for j in range(N+1)])
    rate = STATS[a][0]
    checked = 0
    for j in range(N, 0, -1):
        ceiling = rate*j//6*6
        if 20*(18*j-ceiling) >= 11*(min(27*(a-9), (a-3)*j)-9*j):
            continue
        for deg in range(j):
            w = min(ceiling, max(max(v[h], triangle(h, deg))+tail[j-h]
                                 for h in range(deg+1, j+1)))
            for inside in range(j+1):
                outside = j-inside
                sites = min(inside, 9)
                per_vertex = min(a, sites+outside)-1
                # Give each repeated site two chains before assigning
                # a third one. A site's total degree is truncated.
                M = min(inside*deg, sites*per_vertex,
                        (inside-sites)*per_vertex+(2*sites-inside)*min(deg, per_vertex))
                if inside > 2*sites:
                    M = min(inside*deg, sites*per_vertex)
                c = min(27*(a-9), 18*(a-9)+contact[j]//3, 18*a-243+9*j,
                        9*(a-9+outside)+M, (a-3)*inside+18*outside)
                c -= c%2
                x, y = 18*j-w, c-9*j
                if 20*x >= 11*y:
                    continue
                t = max(0, w-21*outside, 2*w-54*outside, 2*w-54*(a-9),
                        2*w-(54*(a-9)*j)//a)
                must(any(loss <= x and gain >= y and paid <= t+2*(x-loss)
                         for loss, gain, paid in SHORT.get(a, ())), a, j, deg, x, y, t)
                checked += 1
    return checked


@cache
def vertices(a, mixed):
    r, fee, whole = STATS[a]
    d = 27*(a-9) if mixed else whole
    planes = [(-1, 0, 0, 0, 0), (0, -1, 0, 0, 0), (0, 0, -1, 0, 0), (0, 0, 0, -1, 0),
              (r.denominator, -r.numerator, 0, 0, 0), (1, -18, 0, 0, fee),
              (0, 0, 1, 0, d), (0, 3-a, 1, 0, 0), (1, 0, 0, -1, d)]
    if mixed:
        planes.extend([(a-21, 21*(3-a), 21, -2*(a-21), 0),
                       (0, -9, 1, 0, d-9*a), (a, -d, 0, -a, 0)])
    out = set()
    for sub in combinations(planes, 4):
        den = det([v[:4] for v in sub])
        if not den:
            continue
        z = tuple(det([v[:i]+v[4:]+v[i+1:4] for v in sub]) for i in range(4))
        if den < 0:
            z, den = tuple(-j for j in z), -den
        if all(dot(z, p) <= den*p[4] for p in planes):
            out.add(tuple(Q(i, den) for i in z))
    must((0, 0, 0, 0) in out)
    return out


@cache
def cost(a, mixed, l, u):
    if mixed and a < 42:
        return max(l*y-x-u*t/2 for x, y, t in SHORT.get(a, [(0, 0, 0)]))
    p = 18+9*l+(0 if mixed else u)
    return max(dot((1, -p, l, -u if mixed else 0), v) for v in vertices(a, mixed))


def principal(m, l, u):
    r, e, _ = STATS[m]
    j = e/(r-18)
    return max(Q(0), ((1-u)*r-18-9*l-4*u)*j)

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
        must(lo==start and lo<hi and d>0 and 0<=l<=Q(11,20) and u>=0,key,lo)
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
            must(u<=1)
            target = h+l*(3*m*k-J-q+4)-u*K-principal(m,l,u)
        else:
            target = h+l*(n*(n-1)-J)-u*Q(J,9)
        must(target>=d,n,m,key,l,u,d,target)

@cache
def common(a, full, N):
    candidates = [LABELS["padded", a+4*full], LABELS["circle", 102+6*full]]
    return close([6*(min(Q(j*j+3, 2), max(min(j*r, 30*j+e) for r, e in candidates))//6)
                  for j in range(N+1)])


@cache
def supports(m, full):
    N = max(300, CAPS[m][-1][0])
    other = common(m-6, full, N)
    values = common(m, full, N)[:]
    for i, z in enumerate(pairs(m, full, N)):
        if z:
            for j in range(i, N+1):
                values[j] = max(values[j], z+other[j-i])
    must(all(p <= q for p, q in zip(values, values[1:])))
    return values


def intervals():
    rows = []
    must(sorted(CAPS) == list(range(115, 156)))
    for m, caps in sorted(CAPS.items()):
        i = -1
        u = supports(m, True)
        w = supports(m, False)
        for j, y, z in caps:
            must(j > i and u[j] <= y and w[j] <= z, m, j, y, u[j], z, w[j])
            rows.append((m, j, y, z))
            i = j
    must(rows == read("bridge_180.csv"))
    print("Support intervals", len(rows))


def support(n, m, counts):
    k, q, H, K, J = accounts(n, m)
    f = q-4
    A = k*(m-k+1)-f
    must(A >= 0)
    h = max((m+13)//2, 2*k+9)
    if k >= 42:
        h = 92 if n < 183 else 96
    if k >= 45:
        h = 0
    d = (h-1)*(m-h+1)-1
    t = max(0, d+1-m-A)
    T = K-t
    lam, beta = (4, Q(7, 2)) if m < 136 else (Q(16, 3), Q(341, 98))
    constant = H-K+lam*(2*f-J)+3*lam*A+beta*k*(k-1)+(1+lam)*t
    price = 22+9*lam

    def test(j, u, w):
        gap = constant+price*j+Q(lam, 3)*max(0, T-u)+max(0, T-4*j-w-Q(max(0, u-T), 2))
        must(gap > 0, n, m, j, u, w, gap)
        return gap

    u = supports(m, True)
    w = supports(m, False)
    last = max(0, (-constant)//price+1)
    must(last < len(u) and constant+price*last > 0, n, m, last)
    gap, j0 = min((test(j, u[j], w[j]), j) for j in range(last+1))
    counts["chains"] += last+1
    lo = 0
    for hi, a, b in CAPS[m]:
        test(lo, a, b)
        lo = hi+1
    must(constant+price*lo > 0)
    counts["support"] += 1
    if t:
        counts["translations"] += 1
        g = min(2*f, 2*(d-m-A)//3)
        M = m-h
        must(0 < 2*M < m-8 and 0 <= g < 7*(m-9-d//m-k) and d < (m-6)*(m-12))
        for x in range(M+1, m-8):
            y = m-x
            must(x*y > d or (x-2*k-2)*y > g, n, m, x)
            counts["losses"] += 1
        for s in range(7):
            a, b = m-s, k+s
            limit = (6*(d-2*s*(a-s))+4*a*M)//(9*(a-M))
            must(limit > 0)
            for r in range(limit+1):
                value = a*b-b*b-9*a-3*b+13+r*(2*a-2*r-3*b-3)
                must(value > 0, n, m, s, r, value)
                counts["holes"] += 1
    return gap, n, m, j0


def run(write=False):
    bands = defaultdict(list)
    for row in read("five_180.csv"):
        bands[row[:5]].append(row[5:])
    must(len(bands) == 52 and sum(map(len, bands.values())) == 420)
    print("Short degree tests", sum(degrees(a) for a in range(25, 42)))
    checked = {key: check_band(key, parts) for key, parts in bands.items()}
    print("Distinct positive quadratics", sum(x for x, _ in checked.values()),
          "least unscaled gap", min(y for _, y in checked.values()))
    intervals()
    totals = Counter()
    costs = []
    out = ["n,result,cases,quadratics,minimum_demand,support,translations,losses,holes,chains,minimum_support"]
    for n in range(180, 192):
        q = n-2*(n%3 == 0)
        must(comb(20, 2) > q-4)
        conic = max(a for a in range(n+1) if a*(a-1) <= a*(n-a)+2*n)
        must(max(60, 19+conic) < n-7 and n >= 36)
        for a in range(103, 156):
            x = n-a
            must(a*x-x*x-9*a-3*x+13 > 0, n, a)
        use = {key for key in bands if key[0] <= n <= key[1]}
        d = min(v[-1] for key in use for v in bands[key])
        count = Counter()
        count["quadratics"] = sum(checked[key][0] for key in use)
        margins = []
        for m in range(n+1):
            k = n-m
            if m <= 114:
                key, = [key for key in use if key[2] <= m <= key[3]]
                payment(n, m, key, bands[key])
                count["first"] += 1
            elif k == 0:
                count["smooth"] += 1
            elif m >= 4*k+14:
                must(m >= 70)
                count["quarter"] += 1
            else:
                must(m <= 155)
                margins.append(support(n, m, count))
            count["cases"] += 1
        totals.update(count)
        costs.append(min(margins))
        out.append(",".join(map(str, (n, "PASS", n+1, count["quadratics"], d,
                  count["support"], count["translations"], count["losses"],
                  count["holes"], count["chains"], min(margins)[0]))))
    line = "\n".join(out)+"\n"
    report = ROOT/"every-five-n.csv"
    if write:
        report.write_text(line, encoding="ascii", newline="\n")
    else:
        must(line == report.read_text(encoding="ascii"), "stale report")
    print("Totals", dict(totals))
    print("Least support slack, n, m, j", *min(costs))
    print("PASS 180 through 191")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    run(p.parse_args().write)
