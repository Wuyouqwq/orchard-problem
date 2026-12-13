"""Independent integer check of the per-cubic bills in threshold-120.md.

Pass an iterable of (n, m, positive, price, claim) to verify. Price is
four times the unit price and claim is sixteen times the proposed cap.
The saved label and cut inequalities are inputs, audited separately.
Only the standard library is needed.

The two partition problems are inverted here. For t nonempty parts set
q = sum(2*j_i - 11). A single state (q,t,V) covers every total in [3t,V].
Joining states amounts to adding their three entries. The expansion
charge is (q+11t)/2, and the component charge is 2*price*q+2*(144-price)*t.
Both are nondecreasing in q and t throughout the price range.
"""
import csv
from functools import cache
from operator import index
from pathlib import Path


HERE = Path(__file__).resolve().parent
KINDS = ('rank', 'separate', 'split', 'repeat', 'circle')
PRICES = range(44, 97)


def check(ok, *details):
    if not ok:
        raise ValueError(details)


@cache
def labels():
    data = {}
    with (HERE / 'fan_labels_costs0.csv').open(encoding='ascii') as source:
        rows = csv.reader(source)
        head = next(rows)
        prices = tuple(map(int, head[3:]))
        check(head[:3] == ['m', 'tau', 'kind'] and prices[0] == 0
              and prices == tuple(sorted(set(prices))), head)
        for size, tau, kind, *entries in rows:
            key = int(size), kind
            costs = tuple(map(int, entries))
            check(tau == '0' and key not in data and len(costs) == len(prices)
                  and min(costs) >= 0, key)
            data[key] = costs
    check(set(data) == {(m, k) for m in range(12, 148) for k in KINDS},
          'label table domain')
    return prices, data


@cache
def cuts():
    result = {}
    with (HERE / 'deep_cut_base.csv').open(encoding='ascii') as source:
        for row in csv.DictReader(source):
            n, m, k, w = (int(row[key]) for key in ('n', 'm', 'k', 'w'))
            check(n == m+k and (n, m) not in result and w >= 0 and w % 3 == 0, row)
            result[n, m] = w
    check(set(result) == {(n, n-k) for n in range(120, 151) for k in range(n)
                          if 3*k <= n-k < 4*k+14}, 'cut table domain')
    return result


@cache
def circle_limits():
    # The last size that the closed-coset restoration test leaves
    # available, taking one common upper bound per range of n.
    limits = {}
    first = 120
    for last in (121, 125, 140, 150, 179):
        sizes = range(first, last+1)
        bound = max(n-k for n in sizes for k in range(1, n)
                    if n-k < 4*k+14 and (n-k)*(k-9) - k*(k+3) + 13 <= 0)
        limits.update(dict.fromkeys(sizes, bound))
        first = last+1
    return limits


@cache
def capacities(m, circle, only_circle=False):
    # One upper bound on the vertex count at each j starting at j=6.
    # The envelope is taken separately at each knot, before minimising.
    prices, data = labels()
    systems = [data[circle, 'circle']]
    if not only_circle:
        systems.extend(data[m, kind] for kind in KINDS[:-1])
    costs = tuple(map(max, zip(*systems)))
    ans = []
    j = 6
    while True:
        cap = min((j*j+3)//12, min((j*p+b)//6 for p, b in zip(prices, costs)))
        ans.append(cap)
        if cap == costs[0]//6:
            return tuple(ans)
        j += 1


@cache
def strip(size):
    # Direct count by convolution levels, independently of pair_profile.
    width = size-5
    ceiling = size*width//2
    out = []
    for j in range(6, 4*size):
        best = 0
        for c in range(2, j-3):
            value = 0
            for level in range(1, (width+1)//2+1):
                count = j-c+1-2*level
                if count <= 0:
                    break
                count = min(count, c)
                value += (count+1)//2 if 2*level > width else count
            best = max(value, best)
        out.append(min(best, ceiling))
        if best >= ceiling:
            break
    if out[-1] != ceiling:
        out.append(ceiling)
    return tuple(out)


@cache
def states(one, total):
    """All required (q,t,V) after dominance at a fixed q.

    If Vmax >= 5, every v >= 3 through total can use ceil(v/Vmax)
    parts, each with at most len(one)+5 labels. Thus larger q than
    twice the resulting label bound cannot improve either charge.
    In all cases q > 2*total is infeasible for expansion and earns a
    negative bill (4*price > 96).
    """
    top = one[-1]
    check(top >= 3 and all(a <= b for a, b in zip(one, one[1:])), one)
    limit = 2*total
    if top >= 5:
        limit = min(limit, 2*((total+top-1)//top)*(len(one)+5))
    choices = [(2*i+1, v) for i, v in enumerate(one)
               if v >= 3 and (i == 0 or v > one[i-1])]
    rows = [[(0, 0)]]
    kept = []
    for q in range(1, limit+1):
        best = {}
        for cost, size in choices:
            if cost > q:
                break
            for parts, prev in rows[q-cost]:
                t = parts+1
                if 3*t <= total and prev+size > best.get(t, 0):
                    best[t] = min(prev+size, total)
        # Fewer parts covering at least as many vertices dominate.
        row = []
        largest = 0
        for t, end in sorted(best.items()):
            if end > largest:
                row.append((t, end))
                kept.append((q, t, end))
                largest = end
        rows.append(row)
    return tuple(kept)


@cache
def bills(one, total, expanded):
    """Return the exact relaxed cap at each integer price 44 through 96.

    A negative expanded argument means there is no expansion charge.
    Otherwise compute the union of feasible intervals for classes,
    and match each component interval to its last feasible vertex count.
    The partitions for classes and components may be different.
    """
    cells = states(one, total)
    if expanded >= 0:
        change = [0]*(total+2)
        for q, t, end in cells:
            hi = min(end, expanded-3-(q+11*t)//2)
            if hi >= 3*t:
                change[3*t] += 1
                change[hi+1] -= 1
        last = [0]*(total+1)
        active = 0
        for i in range(1, total+1):
            active += change[i]
            last[i] = i if active else last[i-1]
    lines = {0: 0}
    for q, t, end in cells:
        v = last[end] if expanded >= 0 else end
        if v >= 3*t:
            slope = 2*(q-t)
            lines[slope] = max(lines.get(slope, 0), 96*v-288*t)
    return tuple(max(a-b*p for b, a in lines.items()) for p in PRICES)


@cache
def bounds(n, m, positive):
    return at_limit(n, m, circle_limits()[n], cuts().get((n, m), 0) if positive else None)


@cache
def at_limit(n, m, limit, loss):
    if m < 12:
        return (0,)*len(PRICES)
    ordinary = m*(m-1) if m < 17 else m*(m-3)+6
    f = n-4-2*(n % 3 == 0)
    k = n-m
    allowed = ordinary
    if loss is not None:
        allowed = min(allowed, n*(n-1)+f-3*m*k-loss)
    check(allowed >= 0, n, m, allowed)
    main = bills(capacities(m, min(m, limit)), ordinary//6, allowed//6)
    size = m//2
    if m % 2 or size < 8 or (size-k)*(k-1) > f:
        return main
    pair = bills(strip(size), size*(size-5)//2, -1)
    if size >= 12 and m <= limit:
        circle = capacities(size, size, True)
        more = bills(circle, circle[-1], -1)
        pair = tuple(a+b for a, b in zip(pair, more))
    return tuple(map(max, zip(main, pair)))


def verify(records, valid=lambda n, m: 120 <= n <= 179 and m < 4*(n-m)+14, cap=bounds):
    """Check all claims or raise ValueError. Return counts on success."""
    seen = set()
    rows = exact = 0
    for row in records:
        rows += 1
        try:
            n, m, positive, price, claim = map(index, row)
        except (ValueError, TypeError) as error:
            raise ValueError(('invalid integer bill', rows, row)) from error
        check(valid(n, m) and 0 <= m < n
              and positive in (0, 1) and price in PRICES, 'bill domain', rows, row)
        needed = cap(n, m, positive)[price-44]
        check(needed <= claim, 'bill too small', rows, row, needed)
        exact += needed == claim
        seen.add((n, m, positive, price))
    return {'records': rows, 'distinct': len(seen), 'exact': exact}
