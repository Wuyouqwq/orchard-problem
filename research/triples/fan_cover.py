"""Produce contiguous incidence certificates for the short triangles.

Only the search order uses a heuristic. Every accepted closed interval
is tested by integer arithmetic. Verify separately with audit_120.py.
"""

import argparse
import csv
from functools import cache
import math
from io import StringIO

from fan_bills import PRICES, ROOT, last, scores, pure, value, require, test_raw
import numpy as np

START = 120
END = 179
T0 = 12
K = 1000


@cache
def secondary(a):
    return tuple(
        map(
            int,
            np.maximum.reduce(
                [value(n, a) for n in range(START, END + 1) if a <= last(n)]
            ),
        )
    )


@cache
def net(n, m):
    return scores(n) - value(n, m, pure(n, m)) if m else scores(n)


@cache
def weights(lo, hi, b, t):
    # No primary removal at b=0. Only actual (n,m) in a block enter the minimum.
    if not b:
        return tuple(
            map(int, np.minimum.reduce([net(n, 0) for n in range(lo, hi + 1)]))
        )
    out = [net(n, m) for n in range(lo, hi + 1) for m in range(b, min(t, last(n)) + 1)]
    return tuple(map(int, np.minimum.reduce(out)))


def endpoint(n, b):
    d = 9 * (n - b)
    if b:
        return 9001 + math.isqrt((d * (b - 9) * 10**6 - 1) // b)
    return 1 + math.isqrt(d * 10**6 - 1)


def success(n, b, l, r, a, c, need, factor=K + 1):
    if c == 0:
        return True
    if r >= 1000 * a:
        return False
    x = 1000 * a
    u = factor * (a - 9) * c
    if b:
        l -= 9000
        r -= 9000
        x -= 9000
        q = 9 * (b - 9) * K * need
        u *= b
        e = 9000000 * (b - 9) * (n - b)
        # q*(x-t)^2 > factor*c*(a-9)*(e-b*t*t)
        if (q + u) * l <= q * x <= (q + u) * r:
            return e * (q + u) < b * q * x * x
        s = l if q * x < (q + u) * l else r
        return q * (x - s) ** 2 > (u // b) * (e - b * s * s)
    q = 9 * K * need
    e = 9000000 * n
    if (q + u) * l <= q * x <= (q + u) * r:
        return e * (q + u) < q * x * x
    s = l if q * x < (q + u) * l else r
    return q * (x - s) ** 2 > u * (e - s * s)


@cache
def bills(top, i):
    return tuple(
        (a, secondary(a)[i]) for a in range(T0, top + 1) if secondary(a)[i] > 0
    )


@cache
def next_end(n, b, top, l, i, need):
    if need <= 0:
        return l
    data = bills(top, i)

    def ok(r):
        return all(success(n, b, l, r, a, c, need) for a, c in data)

    e = endpoint(n, b)
    if ok(e):
        return e
    if not ok(l + 1):
        return l
    left, right = l + 1, e
    while left + 1 < right:
        r = (left + right) // 2
        if ok(r):
            left = r
        else:
            right = r
    return left


def best(lo, hi, b, t):
    if b and (b * b <= 9 * hi or b < 18):
        return None
    top = t if not b else min(t, hi - b + 9, (hi + 9) // 2)
    needs = weights(lo, hi, b, t)
    rows = []
    l = 0
    end = endpoint(hi, b)
    while l < end:
        best_r = l
        best_i = None
        for i, p in enumerate(PRICES):
            r = next_end(hi, b, top, l, i, needs[i])
            if r > best_r:
                best_i = i
                best_r = r
                if r == end:
                    break
        if best_i is None:
            return None
        rows.append((l, best_r, PRICES[best_i], needs[best_i]))
        l = best_r
    return (lo, hi, b, t, top, rows)


def search(lo, hi):
    out = []
    b = 0
    last_m = last(hi)
    while b <= last_m:
        # First choose as many sizes as possible without removing a row.
        # Then increase the interval of primary sizes while coverage holds.
        t = b if b else math.isqrt(9 * hi) + 1
        result = best(lo, hi, b, t)
        if result is None:
            return None
        z = last_m + 1
        while t + 1 < z:
            mid = (t + z) // 2
            trial = best(lo, hi, b, mid)
            if trial is None:
                z = mid
            else:
                t = mid
                result = trial
        out.append(result)
        b = t + 1
    return out


def search_all():
    lo = START
    while lo <= END:
        # Prefer short lists over a single large rectangle with many slices.
        winners = []
        for hi in range(lo, min(END, lo + 15) + 1):
            boxes = search(lo, hi)
            if not boxes:
                break
            size = sum(
                20 + sum(30 + len(bills(box[4], PRICES.index(r[2]))) for r in box[-1])
                for box in boxes
            )
            winners.append((size / (hi - lo + 1), -hi, boxes))
        require(winners, lo, "no cover")
        _, h, boxes = min(winners)
        print(
            "found",
            lo,
            -h,
            "blocks",
            len(boxes),
            "rows",
            sum(len(b[-1]) for b in boxes),
            flush=True,
        )
        yield from boxes
        lo = 1 - h


def parse_rows(text):
    rows = csv.DictReader(StringIO(text))
    require(
        rows.fieldnames
        == ["first", "last", "low", "high", "top", "left", "right", "P", "need"]
    )
    blocks = []
    key = None
    for row in rows:
        a, b, c, d, t, x, y, p, z = map(int, row.values())
        if (a, b, c, d, t) != key:
            key = (a, b, c, d, t)
            blocks.append((*key, []))
        blocks[-1][-1].append((x, y, p, z))
    return blocks


def rows_text(blocks):
    out = StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(
        ["first", "last", "low", "high", "top", "left", "right", "P", "need"]
    )
    for *header, rows in blocks:
        for row in rows:
            writer.writerow((*header, *row))
    return out.getvalue()


def tables(blocks):
    tops = {}
    for *_, top, rows in blocks:
        for _, _, p, _ in rows:
            tops[p] = max(tops.get(p, 0), top)
    return {p: bills(tops[p], PRICES.index(p)) for p in sorted(tops)}


def fees_text(tabs):
    out = StringIO()
    w = csv.writer(out, lineterminator="\n")
    w.writerow(["P", "a", "cost"])
    for p, entries in tabs.items():
        for a, c in entries:
            w.writerow((p, a, c))
    return out.getvalue()


def lean_text(blocks, tabs):
    s = [
        "import Std",
        "",
        "/- Generated by fan_cover.py. Prices are in quarters,",
        "   payments in sixteenths, endpoints in thousandths. -/",
        "namespace OrchardFan",
        "structure Slice where",
        "  lo : Int",
        "  hi : Int",
        "  price : Int",
        "  need : Int",
        "  rates : List (Int × Int)",
        "",
        "structure Block where",
        "  first : Int",
        "  last : Int",
        "  low : Int",
        "  high : Int",
        "  top : Int",
        "  rows : List Slice",
        "",
    ]
    for p, entries in tabs.items():
        lines = ["(" + str(a) + "," + str(c) + ")" for a, c in entries]
        parts = [",".join(lines[i : i + 7]) for i in range(0, len(lines), 7)]
        s.append(
            f"def rates{p} : List (Int × Int) :=\n  [" + ",\n   ".join(parts) + "]\n"
        )
    s.append("def blocks : List Block := [")
    data = []
    for a, b, c, d, t, rs in blocks:
        lines = [f"⟨{x},{y},{p},{z},rates{p}⟩" for x, y, p, z in rs]
        data.append(f"  ⟨{a},{b},{c},{d},{t},[\n    " + ",\n    ".join(lines) + "]⟩")
    s.append(",\n".join(data) + "]")
    s.extend(["", "end OrchardFan", ""])
    return "\n".join(s)


def check(blocks):
    test_raw()
    dist = set()
    seen = set()
    for a, b, c, d, t, rs in blocks:
        require(
            START <= a <= b <= END
            and 0 <= c <= d <= last(b)
            and (not c or c * c > 9 * b)
        )
        require(t == (d if not c else min(d, b - c + 9, (b + 9) // 2)))
        for n in range(a, b + 1):
            for m in range(c, min(d, last(n)) + 1):
                require((n, m) not in seen, n, m)
                seen.add((n, m))
        l = 0
        need = weights(a, b, c, d)
        for x, y, p, z in rs:
            i = PRICES.index(p)
            require(l == x < y and 0 < z == need[i])
            for r, u in bills(t, i):
                require(success(b, c, x, y, r, u, z), b, c, x, y, p, r, u, z)
                dist.add((b, c, x, y, z, r, u))
            l = y
        require(l == endpoint(b, c), a, b, c, d, l)
    require(seen == {(n, m) for n in range(START, END + 1) for m in range(last(n) + 1)})
    return len(seen), len(dist)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write", action="store_true", help="search and regenerate the three files"
    )
    args = parser.parse_args()
    root = ROOT / "fan_120.csv"
    blocks = (
        list(search_all())
        if args.write
        else parse_rows(root.read_text(encoding="ascii"))
    )
    cases, comparisons = check(blocks)
    tabs = tables(blocks)
    for f, raw in (
        (root.name, rows_text(blocks)),
        ("fan_fees.csv", fees_text(tabs)),
        ("orchard_fan_data.lean", lean_text(blocks, tabs)),
    ):
        path = ROOT / f
        if args.write:
            path.write_text(raw, encoding="utf8", newline="\n")
        else:
            require(path.read_text(encoding="utf8") == raw, f)
    print(
        "PASS fan table",
        cases,
        "cases",
        len(blocks),
        "blocks",
        sum(len(r[-1]) for r in blocks),
        "intervals",
        comparisons,
        "distinct quadratic comparisons",
        sum(map(len, tabs.values())),
        "rates",
    )


if __name__ == "__main__":
    main()
