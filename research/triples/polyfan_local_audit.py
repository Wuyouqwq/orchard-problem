"""Independent audit of the local price columns, without dihedral reduction.

Only the CSV is shared with fan_local.py. All directions and all rotations
are read. The labels of a regular-regular edge are reconstructed from
the stars of its possible G apices.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import csv


def require(test, *data):
    if not test:
        raise ValueError(data)


P = (11, 12, 18, 24)
COUNT = Counter()
USED = set()


def read():
    with Path(__file__).with_name("fan_local.csv").open(encoding="ascii") as f:
        rows = csv.reader(f)
        require(next(rows) == ["key", "11", "12", "18", "24"])
        table = {}
        for key, a, b, c, d in rows:
            require(key not in table)
            table[key] = int(a), int(b), int(c), int(d)
    require(table["X"] == (-1410, -1620, -3240, -4500))
    require(table["E"] == (2760, 2880, 4140, 5400))
    require(table["A"] == (3660, 3960, 5760, 7560))
    for key in ("A", "E", "owe", "cold", "heat"):
        require(min(table[key]) >= 0)
    require(max(table["xb"]) <= 0)
    return table


TABLE = read()


def check(kind, keys, base=0, charged=0, fourths=0):
    # Our right side is 120*(base + charged*p + fourths*(p-6)/4).
    COUNT[kind] += 1
    for i, p in enumerate(P):
        paid = sum(TABLE[k][i]*n for k, n in keys.items())
        need = 120*(base + charged*p) + 30*fourths*(p-6)
        require(paid >= need, kind, keys, p, paid, need)
    USED.update(keys)


def sorted_key(prefix, a, b, sep=""):
    return prefix + sep.join(sorted([a, b]))


def rays(w, i, sign=1):
    return "".join(w[(i+sign*j) % len(w)] for j in range(len(w)))


def consecutive(w):
    n = len(w)
    return [(i, (i+1) % n) for i in range(n)]


def g_vertices():
    # Each possible GG-neighbour run at a G vertex decides the two
    # endpoint labels of every consecutive pair of regular D rays.
    allowed = set()
    for letters in product("RG", repeat=6):
        w = "".join(letters)
        if w == "GGGGGG":
            continue
        longest = max(len(rays(w, i).split("R")[0]) for i in range(6))
        data = Counter()
        for i, j in consecutive(w):
            if w[i] != "R":
                continue
            if w[j] == "R":
                def endpoint(ray):
                    if ray[1] == "R":
                        return "3" if longest == 3 else "0"
                    if ray[2] == "R":
                        return "2"
                    return "5" if longest == 4 else "1" if longest == 3 else "4"
                a = endpoint(rays(w, i, -1))
                b = endpoint(rays(w, j))
                allowed.add((a, b))
                data[sorted_key("g", a, b)] += 1
            if w[i-1] == w[j] == "G":
                def middle(ray):
                    return "2" if ray[2] == "R" else "1" if longest >= 3 else "4"
                data[sorted_key("m", middle(rays(w, i)), middle(rays(w, i, -1)))] += 1
        if longest <= 2:
            check("G", data, base=6)
        else:
            check("G", data, charged=1, fourths=2*(longest-4))
    require(all((b, a) in allowed for a, b in allowed))
    return allowed


def ordinary():
    # The sectors at the ordinary vertex are either broken (Q) or
    # triangular. For a triangle on two R rays we also read its exterior.
    for w in product("RHX", repeat=4):
        choices = [
            ("Q", "G", "F", "D") if w[i] == w[j] == "R" else ("Q", "T")
            for i, j in consecutive(w)
        ]
        for sectors in product(*choices):
            broken = sectors.count("Q")
            if any(w[i] == "X" and "Q" not in (sectors[i-1], sectors[i])
                   for i in range(4)):
                continue
            if not broken and "H" not in w:
                if any(sectors[i] != "F" and sectors[i+2] != "F" for i in (0, 1)):
                    continue
            data = Counter(X=1, A=w.count("H"), E=broken)
            for i, j in consecutive(w):
                if sectors[i] in ("G", "F", "D") and sectors[i-1] == sectors[(i+1) % 4] == "Q":
                    data["xb"] += 1
                if w[i] == "X":
                    if broken == 1 and "H" not in w:
                        data["owe"] += 1
                    if broken >= 2:
                        data["owe"] -= 1
                if w[i] == "R":
                    def side(s, other):
                        return {"Q": "Q", "G": "R0", "F": "R1", "D": "R2", "T": other}[s]
                    l = side(sectors[i-1], w[i-1])
                    r = side(sectors[i], w[j])
                    data[sorted_key("e", l, r, "-")] += 1
                    if {l, r} == {"Q", "R0"} and broken >= 2:
                        data["cold"] -= 1
                    if {l, r} == {"R0", "R1"} and broken >= 1:
                        data["cold"] -= 1
            check("X", data)


def choices(w, flags):
    domains = []
    for i in range(6):
        if w[i] != "G":
            domains.append("-")
            continue
        sides = {flags[i-1], flags[i]}
        if sides == {0}:
            domains.append("03")
        elif 1 not in sides:
            domains.append("2")
        elif 0 in sides:
            domains.append("145")
        else:
            domains.append("14")
    return product(*domains)


def star(w, f, flags, tag, ends):
    # Direction i points to the neighbour in slot i. An edge (i,j)
    # is stored without orientation, so the reverse reading does not
    # reuse the sector index conventions of the price generator.
    failed = {frozenset((i, j)) for i, j in consecutive(w) if f[i]}
    def sector(i, j):
        return int(frozenset((i % 6, j % 6)) in failed)

    data = Counter(E=len(failed), A=w.count("H"))
    saved = 0
    for i, j in consecutive(w):
        if flags[i] == 1 and ("4" in (tag[i], tag[j])) and tag[i] != tag[j]:
            z = i if tag[i] != "4" else j
            wide = tag[z] == "5" or flags[z-1] == flags[z] == 1
            saved += 1 + int(wide)

        if w[i] == "G":
            if flags[i-1] and flags[i]:
                labels = ["4" if q == 1 and tag[i] == "4" else str(q)
                          for q in (flags[i-1], flags[i])]
                data[sorted_key("m", *labels)] -= 1
            if tag[i] == "3":
                # Orient from V to a and use the order V a d b X' c.
                for sign in (-1, 1):
                    word = rays(w, i, sign)
                    if word == "GRXRXR" and len(failed) == 1 and sector(i+3*sign, i+4*sign):
                        data["cold"] += 1
                    if (word[2] == "R" and word[4] == "X"
                            and not sector(i+sign, i+2*sign)
                            and not sector(i+4*sign, i+5*sign)):
                        data["heat"] += 1

        elif w[i] == "X":
            def xpos(d):
                if sector(i, i+d):
                    return "Q"
                r = w[(i+d) % 6]
                if r != "R":
                    return r
                if sector(i+d, i+2*d):
                    return "R1"
                return "R0" if w[(i+2*d) % 6] == "G" else "R2"
            data[sorted_key("e", xpos(-1), xpos(1), "-")] -= 1

        elif w[i] == "R" and "G" in (w[i-1], w[j]):
            # Read the edge to w first, the G apex V second.
            # The other positions in order are R,T,U and the opposite apex.
            for sign in (-1, 1):
                if w[(i+sign) % 6] == "G":
                    break
            def adjacent(offset):
                return sector(i+offset*sign, i+(offset+1)*sign)
            key = tag[(i+sign) % 6]
            g = "G"+key
            opp = w[(i-sign) % 6]
            if adjacent(5):
                opp = "Q" + str(adjacent(3))
            elif opp == "G":
                opp = "G" + tag[(i-sign) % 6]
            elif opp == "X":
                opp += str(adjacent(4))
            if key == "1":
                if opp == "X1" or opp == "R" and adjacent(3):
                    data["heat"] -= 1
                if opp == "X0" and (failed or "H" in w):
                    data["cold"] -= 1
            a, b = sorted((g, opp))
            end = "a"+a+b+str(int(bool(failed)))
            data[end] += 1
            ends.add((end, a, b))
    check("R", data, base=6, fourths=-saved)

def regular():
    ends = set()
    for letters in product("GXRH", repeat=6):
        w = "".join(letters)
        # A G letter forces both adjacent sectors triangular and both
        # adjacent neighbours regular.
        if any(w[i] == "G" and {w[i-1], w[j]}-{"G", "R"}
               for i, j in consecutive(w)):
            continue
        masks = [(0,) if "G" in (w[i], w[j]) else (1, 0)
                 for i, j in consecutive(w)]
        flagsets = [(1, 2) if w[i] == w[j] == "G" else (0,)
                    for i, j in consecutive(w)]
        for f in product(*masks):
            if not any(f) and "X" not in w and "H" not in w:
                continue
            for flags in product(*flagsets):
                for tag in choices(w, flags):
                    star(w, f, flags, tag, ends)
    return ends


def edges(ends, allowed):
    for (k, a, b), (m, r, s) in product(sorted(ends), repeat=2):
        if b[0] != s[0]:
            continue
        orderings = [(r, s)] if s[0] != "G" else [(r, s), (s, r)]
        for first, other in orderings:
            data = Counter([k, m])
            if (a[1], first[1]) not in allowed:
                continue
            data[sorted_key("g", a[1], first[1])] += 1
            if b[0] == "G":
                if (b[1], other[1]) not in allowed:
                    continue
                data[sorted_key("g", b[1], other[1])] += 1
            elif b == other == "X1":
                data["xb"] += 1
            if a == first == "G5":
                if b == other == "Q0":
                    COUNT["polygon"] += 1
                    continue
                if b[0] == "X" and "0" in (k[-1], m[-1]):
                    COUNT["ordinary triangle"] += 1
                    continue
            check("ends", Counter({key: -v for key, v in data.items()}))


def main():
    allowed = g_vertices()
    ordinary()
    ends = regular()
    edges(ends, allowed)
    require(set(TABLE) == USED, set(TABLE)-USED, USED-set(TABLE))
    rows = sum(COUNT[k] for k in ("G", "X", "R", "ends"))
    print("PASS unquotiented local counts", dict(COUNT),
          "endpoint types", len(ends), "price inequalities", len(P)*rows)


if __name__ == "__main__":
    main()
