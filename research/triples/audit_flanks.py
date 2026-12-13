"""Coefficient expansion, local disjointness and the forced-double budgets.

Expand in six formal variables and independently price the marked slots
and sector requests. All payments below are integral sixteenths of the
mean half unit. These are label checks, not searches over arrangements.
"""
from collections import Counter
from itertools import permutations, product
from check_282_cap import require


def expand(parallel, swap):
    # Monomials are tuples of variable indices. Expand every determinant
    # permutation before collecting equal terms.
    def line(j, upper):
        i = j+int(upper ^ swap)
        if parallel:
            return [[(1,())],[(1,(j,)),(1,(j+1,))],[(-1,(i,))]]
        return [[(1,(j,j+1))],[(1,())],[(-1,(i,))]]

    def minor(i, component):
        u, v = line(i+2, True), line(i, False)
        j, k = (component+1)%3, (component+2)%3
        for sign, a, b in [(1,j,k),(-1,k,j)]:
            for (s,x),(t,y) in product(u[a],v[b]):
                yield sign*s*t, x+y

    result = Counter()
    for p in permutations(range(3)):
        orientation = 1 if (p[0]+1)%3 == p[1] else -1
        for (i,a),(j,b),(k,c) in product(*(minor(r,p[r]) for r in range(3))):
            result[tuple(sorted(a+b+c))] += orientation*i*j*k
    return {m:v for m,v in result.items() if v}


# R, G, T, U, K, F, special bonus, net reduction, B, Q0, c, double,
# drop, per-ray, half-token, isolated credit, reserve, link, extra split.
prices = [
    (190,138,124,68,124,-80,66,12,85,28,37,80,14,20,15,12,0,10,24),
    (408,312,264,168,288,-176,192,24,192,12,72,180,24,72,24,48,48,24,48),
    (606,438,372,222,396,-284,210,24,273,84,90,279,24,108,33,48,48,24,48),
]


def corners(values):
    R,G,T,U,K,F,beta,take,B,Q0,c,double,drop,per,half,refund,reserve,link,L = values
    cover = not reserve
    z = 16 if cover else 0
    q = T-48-2*per
    s = q-2*half
    count = Counter()
    least = 1000000

    # Rebuild the available money at each of the two transverse
    # singleton supports. A new paired claim occupies at most one end.
    for signs in product((0,1), repeat=2):
        if not any(signs):
            continue
        for ends in product((0,1), repeat=4):
            if any(sum(ends[2*j:2*j+2]) > 1 for j in range(2) if signs[j]):
                continue
            require((8-sum(ends))*s >= sum(signs)*take+2*reserve)
            count['two doubles'] += 1
    for l,r in product((0,1), repeat=2):
        require((4-l-r)*s >= take)
        count['one double'] += 1
    require(2*(G-B)-R+16 == F+take)
    require(16+G-2*(c+double) == F)
    require(16+G+T//2-R-Q0-(beta+take) == F)
    require(G-2*B-T+R >= take)

    for fail in product((0,1), repeat=6):
        if sum(fail) < 2:
            continue
        for exc in product((0,1), repeat=6):
            g = sum(not (fail[i-1] or fail[i] or exc[i-1] or exc[i] or exc[(i+1)%6])
                    for i in range(6))
            bill = (48,U,T,G)[g] if any(exc) else G if g == 3 else K
            if not cover and not any(exc) and sum(fail) == 2 and any(
                    fail[i] and fail[i+3] for i in range(3)):
                bill += 48
            for i, active in enumerate(fail):
                if not active:
                    continue
                sides = []
                for j,d in [(i,-1),((i+1)%6,1)]:
                    adj = exc[(j+d)%6]
                    choices = [0]
                    if not fail[(i+d)%6]:
                        if exc[j]:
                            choices.append(Q0 if adj else B)
                        elif adj and not fail[(i+2*d)%6]:
                            choices.append(double if fail[(i+3*d)%6] else c)
                    sides.append(choices)
                pairs = []
                for l,r in product(*sides):
                    x = exc[i]+exc[(i+1)%6]
                    unused = 2-bool(l)-bool(r)
                    top = unused*beta//2
                    if not x and unused:
                        top = max(top,(1+unused)*drop)
                    if x == 1 and not (r if exc[i] else l):
                        top += drop
                    if cover and x == 2 and l == r == B:
                        top -= 12
                    pairs.append(l+r+top)
                    count['requests'] += 1
                bill += max(pairs)
            least = min(least,R*sum(fail)-bill)
            count['masks'] += 1
    require(least >= 0, values, least)

    def isolated(arrive, need):
        return (half-refund)*arrive+reserve*need

    def split(arrival, accepted, carry):
        transfer = L-s*(2*arrival+1)*cover
        return (48+3*per+z+isolated(arrival,not carry)+carry*transfer+
                (half if accepted else q))

    # Reconstruct individual charges on each block by its two ends.
    # A visible missing middle has at most one reservation, and a
    # missing shared flank with both middles has no second arrival.
    for bits in product((0,1), repeat=7):
        if all(bits):
            continue
        slots = (1,)+bits+(1,)
        blocks = [slots[i:i+3] for i in range(0,8,2)]
        sizes = list(map(sum,blocks))
        missing = [b == (1,0,1) for b in blocks]
        request = any(blocks[i:i+2] == [(1,1,0),(0,1,1)] for i in range(3))
        eligible = set()
        for j, n in enumerate(sizes):
            if n < 3:
                continue
            if j and blocks[j-1][1]:
                eligible.add(j)
            if j < 3 and blocks[j+1][1]:
                eligible.add(j+1)

        def block(j, four):
            n = sizes[j]
            if n != 2:
                return [48,U,0,G][n]
            left = four if not j else sizes[j-1] == 3
            right = four if j == 3 else sizes[j+1] == 3
            base = 48+2*per
            if not missing[j]:
                if not left and not right:
                    return base+q
                far = j+1 if left else j-1
                return base+half*(2-blocks[far][1])
            charges = []
            for l,r in product((0,1),repeat=2):
                if l and (r or (j and missing[j-1])):
                    continue
                if r and j < 3 and missing[j+1]:
                    continue
                charges.append(isolated(left,l)+isolated(right,r))
            return base+max(charges)

        for shape in ('four','split','opposite'):
            total = 16-R+sum(block(j,shape == 'four') for j in range(4))
            total -= 2*R+take*len(eligible)+request*link
            x,y = sizes[0] == 3, sizes[-1] == 3
            if shape == 'four':
                total += drop
                if sizes.count(3) == 3:
                    total -= min(2*s+L,4*s+reserve+2*s*cover)
                if sizes.count(3) == sum(missing) == 2:
                    total -= 2*s
            elif shape == 'split':
                total += max(split(x,y,linked) for linked in (0,1))-R
                if not cover and not y and sizes.count(3) == 3:
                    total -= 2*s
            else:
                top = 48+2*per+z+sum(max(isolated(i,1) for i in range(m,3)) for m in (x,y))
                total += min(K,top)+link-R
            require(total <= F, shape, values, blocks, total, F)
            count[shape] += 1

    for marks in product((0,1), repeat=4):
        if all(marks):
            continue
        total = 0
        for j,full in enumerate(marks):
            if full:
                total += R+drop
                continue
            l,r = marks[j-1],marks[(j+1)%4]
            costs = [48+2*c,T+c*(not (l and r)),K+link]
            if not (l and r):
                costs.append(G+c)
            for p,b,k in product((0,1), repeat=3):
                if (p >= l and b >= r) or (b >= l and p >= r):
                    costs.append(split(p,b,k))
            total += max(costs)
        require(total <= 4*R, marks, total)
        count['regular'] += 1
    return dict(count), least


if __name__ == '__main__':
    for parallel in (False, True):
        left, right = (expand(parallel,swap) for swap in (False,True))
        require(left and left == right)
        print('parallel' if parallel else 'axes','common monomials',len(left))
    for values in prices:
        counts, slack = corners(values)
        print('forced-double audit',values[0],counts,'minimum mask slack in sixteenths',slack)
