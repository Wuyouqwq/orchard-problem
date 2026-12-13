"""Generate or check all integer label prices in fan_labels_costs0.csv.

With no arguments, verify the published table. Use --write PATH for a new
file. Every proposed allocation is checked with Python integers.
"""
import argparse
from collections import Counter
import csv
import io
import os
from pathlib import Path

for key in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS',
            'OMP_NUM_THREADS'):
    os.environ[key] = '1'

import numpy as np
from scipy.sparse import csr_array
from scipy.sparse.csgraph import maximum_flow
from fan_labels import circle, rank, repeat, separate, split

P = [0, 5, 8, 10, 11, 12, 14, 16, 18, 20, 23, 28, 34, 40, 46, 52, 58, 64, 70, 76, 82]
KINDS = ('circle', 'rank', 'repeat', 'separate', 'split')
TABLE = Path(__file__).with_name('fan_labels_costs0.csv')


def allmodels(m):
    for residue in range(3):
        yield 'circle', list(circle(m, residue))
    # Reverse the line for sums above the midpoint.
    for sigma in range(12, 3*(m-1)//2+1):
        yield 'rank', list(rank(m, sigma))
    for length in range(4, m//2+1):
        n = m-length
        if n >= 8:
            for parity in range(2):
                yield 'split', list(split(n, length, parity))
    if m//2 >= 8:
        yield 'repeat', list(repeat(m//2))
    for x in range(4, m//3+1):
        yield 'separate', list(separate(x, (m-x)//2))


class Graph:
    def __init__(self, rows):
        entries = {}
        self.cols = [[entries.setdefault((k, z), len(entries))
                      for k, z in enumerate(row[1:])] for row in rows]
        self.offset = 2+len(rows)
        self.size = self.offset+len(entries)
        a = np.arange(2, self.offset, dtype=np.int32)
        b = np.arange(self.offset, self.size, dtype=np.int32)
        self.fr = np.r_[np.zeros(len(rows), dtype=np.int32), np.repeat(a, 3), b]
        self.to = np.r_[a, np.asarray(self.cols, dtype=np.int32).ravel()+self.offset,
                        np.ones(len(b), dtype=np.int32)]
        self.cap = np.full(len(self.fr), 6, dtype=np.int32)
        if any(w != 6 or len(z) != 3 for w, *z in rows):
            raise ArithmeticError('wrong number of labels or units')

    def cost(self, p):
        self.cap[4*len(self.cols):] = p
        network = csr_array((self.cap, (self.fr, self.to)), shape=(self.size, self.size))
        flow = maximum_flow(network, 0, 1).flow.tocsr()
        # Only the three transfers out of each row are used. No claimed
        # value, success flag or optimality assertion enters the bound.
        loads = [0]*(self.size-self.offset)
        left = 0
        ix = flow.indices.tolist()
        data = flow.data.tolist()
        ind = flow.indptr.tolist()
        for i, cols in enumerate(self.cols, 2):
            alloc = {ix[j]-self.offset: data[j] for j in range(ind[i], ind[i+1])}
            rest = 6
            for label in cols:
                amount = alloc.get(label, 0)
                if type(amount) is not int or not 0 <= amount <= rest:
                    raise ArithmeticError('row payment', p, i)
                loads[label] += amount
                rest -= amount
            left += rest
        if max(loads) > p:
            raise ArithmeticError('entry over capacity', p)
        return left


def generate():
    stream = io.StringIO()
    writer = csv.writer(stream, lineterminator='\n')
    writer.writerow(['m', 'tau', 'kind', *P])
    seen, calls, cap = Counter(), 0, Counter()
    for m in range(12, 148):
        for kind, rows in allmodels(m):
            if not rows:
                continue
            seen[kind] += 1
            last = 6*len(rows)
            cap[kind, 0] = max(cap[kind, 0], last)
            graph = None
            for p in P[1:]:
                # Any cheaper allocation remains valid at the higher price.
                if last <= cap[kind, p]:
                    continue
                if graph is None:
                    graph = Graph(rows)
                last = graph.cost(p)
                calls += 1
                cap[kind, p] = max(cap[kind, p], last)
        for kind in KINDS:
            writer.writerow([m, 0, kind, *(cap[kind, p] for p in P)])
        if m % 20 == 0:
            print('through', m, 'forward allocations', calls, flush=True)
    print('nonempty models', dict(seen), 'forward allocations', calls)
    return stream.getvalue()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', type=Path)
    options = parser.parse_args()
    data = generate()
    if options.write:
        options.write.write_text(data, encoding='ascii', newline='\n')
        print('wrote', options.write)
    elif data == TABLE.read_text(encoding='ascii'):
        print('PASS', TABLE.name, '680 rows')
    else:
        raise ArithmeticError('table mismatch', TABLE)
