"""Integer check of the fixed twelve labels in polyfan_cubic.md.

The only subsets inspected are subsets of this single index table.
There is no search for real points, arrangements or incidence patterns.
"""
from itertools import combinations, permutations, product


TABLE = {
    "v": (0, 0, 0), "w": (0, 1, -1), "u": (1, 0, -1), "k": (1, 1, -2),
    "x": (1, -1, 0), "l'": (2, -1, -1), "t": (0, -1, 1), "n": (2, 0, -2),
    "y": (-1, 0, 1), "m": (0, 2, -2), "z": (-1, 1, 0), "l": (-1, 2, -1),
}
ORDERS = {"v": "w u x t y z", "w": "v u k m l z", "u": "v w k n l' x"}
PENCILS = (
    ("t", "v", "w", "m"),
    ("y", "v", "u", "n"),
    ("l", "w", "u", "l'"),
)
ROWS = tuple(frozenset((i, j) for j in range(-1-(i == 2), 3-(i == 2)))
             for i in range(3))
ALL = frozenset.union(*ROWS)
TRIPLES = {a: frozenset(enumerate(q)) for a, q in TABLE.items()}


def require(value, *detail):
    if not value:
        raise ArithmeticError(detail)


def incidences():
    labels = {q for q in product(*(sorted(j for _, j in row) for row in ROWS))
              if sum(q) == 0}
    require(set(TABLE.values()) == labels and len(labels) == len(TABLE) == 12)
    for i, pencil in enumerate(PENCILS):
        shared = ROWS[i] & TRIPLES[pencil[0]]
        for name in pencil:
            require(shared <= TRIPLES[name], name)
        partners = frozenset.union(*(TRIPLES[name] for name in pencil))-shared
        require(len(shared) == 1 and partners == ALL-ROWS[i], pencil)
    for name, order in ORDERS.items():
        around = order.split()
        common = []
        for b in around:
            shared = TRIPLES[b] & TRIPLES[name]
            require(len(shared) == 1, name, b)
            common.append(shared)
        require(common[:3] == common[3:] and len(set(common)) == 3, name)
        for b, c in zip(around, around[1:]+around[:1]):
            shared = TRIPLES[b] & TRIPLES[c]
            require(len(shared) == 1 and not shared & TRIPLES[name], name, b, c)


def pencils():
    stars = {}
    cycles = {(-1, 0, 1), (0, 1, -1), (1, -1, 0)}
    odd = set(permutations((-1, 0, 1)))-cycles
    for name, order in ORDERS.items():
        center = TABLE[name]
        def shifted(q):
            return frozenset((i, v+center[i]) for i, v in enumerate(q))
        even_lines = [shifted(q) for q in cycles]
        odd_lines = [shifted(q) for q in odd]
        require(set(even_lines + odd_lines) == {TRIPLES[b] for b in order.split()}, name)
        intersections = [a & b for a, b in product(even_lines, odd_lines)]
        require(all(len(s) == 1 for s in intersections) and len(set(intersections)) == 9)
        stars[name] = frozenset.union(*intersections)
        require(TRIPLES[name] <= stars[name])
    total = 0
    for a, b, c in permutations(stars.values()):
        require(len(a & b) == 7 and len(a | b) == 11)
        for extra in b-a:
            known = a | {extra}
            require(len(known & b) == 8)
            known |= b
            require(len(known & c) == 8 and (known | c) == ALL)
            total += 1
    return total


def lines():
    # Correct the r index so the common sum is one.
    def shift(v):
        i, j = v
        return j + (i == 2)
    degree = {-1: 3, 0: 4, 1: 3, 2: 2}
    for v in ALL:
        require(sum(v in triple for triple in TRIPLES.values()) == degree[shift(v)])
    unavailable = set()
    for a, b in combinations(ALL, 2):
        if a[0] != b[0] and not any(a in t and b in t for t in TRIPLES.values()):
            unavailable.add(tuple(sorted((shift(a), shift(b)))))
    require(unavailable == {(-1, -1), (1, 2), (2, 2)})
    for small in combinations(ALL, 3):
        require(any(t.isdisjoint(small) for t in TRIPLES.values()))
    large = []
    for four in combinations(ALL, 4):
        if any(len(t.intersection(four)) >= 2 for t in TRIPLES.values()):
            continue
        row = frozenset(four)
        large.append(row)
        hits = sum(not row.isdisjoint(t) for t in TRIPLES.values())
        require((hits == 12) == (row in ROWS))
        if row not in ROWS:
            require(hits == 9 and sorted(map(shift, row)) == [1, 2, 2, 2])
    require(len(large) == 6)
    for five in combinations(ALL, 5):
        require(any(len(t.intersection(five)) >= 2 for t in TRIPLES.values()))
    covers = [set(x) for x in combinations(large, 3) if frozenset.union(*x) == ALL]
    require(covers == [set(ROWS)])
    return len(large)


if __name__ == "__main__":
    incidences()
    print("PASS 12 labels, 12 exact triples, 3 pencils,", pencils(),
          "choices of seed,", lines(), "four-point candidates and one row partition")
