"""Reverse-oriented integer allocation audit for fan-labels.md.

Build each label system independently, checking the table as an upper bound.
Check both the binary arc implications and the lifted pair height formula.
"""
from collections import Counter, defaultdict
import csv
from itertools import product
import os
from pathlib import Path

for key in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS',
            'OMP_NUM_THREADS'):
    os.environ[key] = '1'

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow
from fan_labels import pair_profile, slices


def require(cond, *info):
    if not cond:
        raise ArithmeticError(info)


def arcs():
    # Each of a gap and its complement has one of three states. Both
    # cannot be below h. No assumptions on the sum of the gaps are needed.
    states = [(i, j) for i, j in product(range(3), repeat=2) if i or j]
    left = 0
    for gaps in product(states, repeat=3):
        f, g, fb, gb = [[p[k] == value for p in gaps]
                        for k, value in ((0, 0), (0, 1), (1, 0), (1, 1))]
        if all((f[i] ^ gb[i-1]) == (gb[i] ^ f[i-1]) == fb[(i+1) % 3]
               and (g[i] ^ fb[i-1]) == (fb[i] ^ g[i-1]) == f[(i+1) % 3]
               for i in range(3)):
            require(gaps == ((2, 2),)*3, gaps)
            left += 1
    require(left == 1, left)
    print('arc states', len(states)**3, 'survivors', left)


def lifts():
    checks = 0
    for n in range(8, 74):
        profile = pair_profile(n)
        top = 3*n*(n-5)
        require(profile[:6] == (0,)*6 and len(profile) == 4*n+1 and profile[-1] == top)
        for j in range(6, 4*n):
            mx = 0
            for x in range(4, j-1):
                count = 0
                for k in range(1, (n-4)//2+1):
                    span = min(j-x, max(0, x+1-2*k))
                    count += (span+1)//2 if 2*k > n-5 else span
                require(count == slices(n, j, j-x), n, j, x, count)
                checks += 1
                mx = max(mx, count*6)
            require(profile[j] == min(top, mx), n, j, mx)
    print('integer strip checks', checks)


def read():
    table = {}
    path = Path(__file__).with_name('fan_labels_costs0.csv')
    prices = (0, 5, 8, 10, 11, 12, 14, 16, 18, 20, 23, 28, 34, 40, 46, 52, 58, 64, 70, 76, 82)
    with path.open(encoding='ascii') as f:
        reader = csv.reader(f)
        require(next(reader) == ['m', 'tau', 'kind', *map(str, prices)])
        for m, t, kind, *data in reader:
            key = int(m), kind
            require(t == '0' and key not in table and len(data) == len(prices))
            costs = tuple(map(int, data))
            require(all(c >= 0 for c in costs) and costs == tuple(sorted(costs, reverse=True)))
            table[key] = dict(zip(prices, costs))
    kinds = ('rank', 'separate', 'repeat', 'split', 'circle')
    require(set(table) == set(product(range(12, 148), kinds)))
    for m, kind in product(range(13, 148), kinds):
        require(all(table[m-1, kind][p] <= table[m, kind][p] for p in prices))
    return table


def blocks(n):
    # Upper half of the literal sums after subtracting (1,3,5).
    # Ranks i<j<k with gaps >=3 become strict in [0,n-7].
    t = n-6
    groups = defaultdict(list)
    half = (3*(t-1)+1)//2
    for z in range(t-1, 1, -1):
        for y in range(z-1, 0, -1):
            for x in range(y-1, max(-1, half-y-z-1), -1):
                groups[x+y+z].append((z, x, y))
    for _, rows in sorted(groups.items()):
        yield 'rank', rows

    # Gap list traversed backwards. Group by a-b mod 3, a fixed
    # residue equivalent to fixing a-c for a+b+c=n.
    groups.clear()
    for c in range(n-6, 2, -1):
        for a in range(n-c-3, 2, -1):
            b = n-c-a
            groups[(a-b) % 3].append((b-c, c-a, a-b))
    for _, rows in sorted(groups.items()):
        yield 'circle', rows

    # Traverse the complete grid order N, including the equal case.
    for N in range(n-4, max(8, (n+1)//2)-1, -1):
        groups.clear()
        for d in range(N-3, 2, -1):
            for i in range(n-N-2, 0, -1):
                groups[(d-i) % 2].append((i-d, i, i+d))
        for _, rows in sorted(groups.items()):
            yield 'split', rows

    if n >= 16:
        yield 'repeat', [(j, i, i+j) for j in range(n//2-2, 3, -1)
                         for i in range(j-3, 0, -1)]
    for x in range(n//3, 3, -1):
        y = (n-x)//2
        yield 'separate', [(j, i, i+j) for j in range(y-2, 0, -1)
                           for i in range(x-2, 0, -1)]


def reverse(rows, p):
    names = {key: i+1 for i, key in enumerate(sorted({item for r in rows for item in enumerate(r)}))}
    start = 1+len(names)
    end = start+len(rows)
    edges = {(0, i): p for i in range(1, start)}
    for i, row in enumerate(rows, start):
        edges[i, end] = 6
        for key in enumerate(row):
            edges[names[key], i] = 6
    u, v = zip(*edges)
    network = csr_matrix((list(edges.values()), (u, v)), shape=(end+1, end+1), dtype=np.int32)
    flow = maximum_flow(network, 0, end).flow.tocoo()
    balance = [0]*(end+1)
    for a, b, x in zip(flow.row.tolist(), flow.col.tolist(), flow.data.tolist()):
        require(type(x) is int)
        if x > 0:
            require(x <= edges.get((a, b), 0), a, b, x)
            balance[a] -= x
            balance[b] += x
    require(balance[0]+balance[-1] == 0 and not any(balance[1:-1]))
    return 6*len(rows)-balance[-1]


def verify(table):
    seen = Counter()
    calls = 0
    tests = 0
    for n in range(147, 11, -1):
        for kind, rows in blocks(n):
            seen[kind] += 1
            cost = table[n, kind]
            left = 6*len(rows)
            require(left <= cost[0], kind, n, 0, left)
            # A higher price can keep an old allocation. On a straight
            # segment of the target table take a convex combination of
            # the two allocations at the ends.
            slope = None
            keys = []
            prices = tuple(cost)
            for j in range(1, len(prices)):
                a, b = prices[j-1:j+1]
                s = cost[b]-cost[a], b-a
                if slope is None or s[0]*slope[1] != s[1]*slope[0]:
                    keys.append(a)
                slope = s
            keys.append(prices[-1])
            for p in keys[1:]:
                if left > cost[p]:
                    left = reverse(rows, p)
                    calls += 1
                require(0 <= left <= cost[p], kind, n, p, left, cost[p])
            tests += len(prices)
        if n % 20 == 0:
            print('through', n, 'reverse allocations', calls, flush=True)
    print('PASS', dict(seen), 'prices', tests, 'reverse allocations', calls)


if __name__ == '__main__':
    arcs()
    lifts()
    verify(read())
