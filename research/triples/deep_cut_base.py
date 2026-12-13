"""Build or check the elementary loss cutoffs at n=120..150.

Default mode checks the saved rows by a direct replay. --write replaces only
deep_cut_base.csv and its Lean table, using the endpoint test described in deep-cut.md.
"""
import argparse
import csv
from pathlib import Path

TARGET = Path(__file__).with_name("deep_cut_base.csv")
HEADER = ("n", "m", "k", "w", "M", "H", "s")

LEAN = TARGET.with_name("orchard_deep_cut_data.lean")


def lean_data(data):
    lines = ["import Std", "", "/- From deep_cut_base.csv via deep_cut_base.py. -/",
             "namespace OrchardDeepCut", "", "structure Row where",
             "  w : Int", "  M : Int", "  H : Int", "  s : Int", "",
             "def table : List (List Row) := ["]
    for n in range(120, 151):
        row = sorted((m, (w, M, H, s)) for j, m, _, w, M, H, s in data if n == j)
        entries = ["⟨" + ",".join(map(str, a)) + "⟩" for _, a in row]
        lines.append("  [" + ", ".join(entries) + ("]" if n == 150 else "],"))
    lines += ["]", "", "def row (n m : Int) : Row :=",
              "  if 120 ≤ n ∧ n ≤ 150 ∧ 3*(n-m) ≤ m ∧ m < 4*(n-m)+14 then",
              "    let band := table[(n-120).toNat]?.getD []",
              "    band[(m-(3*n+3)/4).toNat]?.getD ⟨0,0,0,0⟩",
              "  else ⟨0,0,0,0⟩", "", "def target (n m : Int) : Int := (row n m).w",
              "", "end OrchardDeepCut", "#print axioms OrchardDeepCut.target", ""]
    return "\n".join(lines)


def sizes():
    for n in range(120, 151):
        for m in range((3*n+3)//4, (4*n+18)//5):
            yield n, m, n-m


def trial(n, m, k, w):
    """Try W <= w-3. The endpoints include every possible outlier count."""
    f = n-4-2*(n % 3 == 0)
    g = 2*min(f, (w-3)//3)
    D = m+k*(m-k+1)-f+w-3
    allowed = [x for x in range(m+1)
               if x*(m-x) <= D and (x-2*k-2)*(m-x) <= g]
    for M, H in zip(allowed, allowed[1:]):
        if 2*M >= H or 6*(H-D//m-k-1) <= g:
            continue
        if (m-5)*(m-10) <= D or 4*(m-k-4) <= g:
            continue
        s = min(1, g//(H-D//m-k-1))
        for i in range(s+1):
            u, l = m-i, k+i
            C = u*l-l*l-9*u-3*l+13
            if C <= 0 or u-M-l-1 <= 0:
                break
            R = max(0, (4*u*M-3*C)//(9*(u-M-l-1)))
            if C+R*(2*u-2*R-3*l-3) <= 0:
                break
        else:
            return M, H, s
    return None


def propose(n, m, k):
    # Only a successful endpoint is used. No maximality is required.
    low, high = 0, k*(k-1)//3+n+1
    while high-low > 1:
        mid = (low+high)//2
        if trial(n, m, k, 3*mid) is not None:
            low = mid
        else:
            high = mid
    return n, m, k, 3*low, *(trial(n, m, k, 3*low) if low else (0, 0, 0))


def write():
    data = [propose(*p) for p in sizes()]
    with TARGET.open("w", encoding="ascii", newline="") as out:
        table = csv.writer(out, lineterminator="\n")
        table.writerow(HEADER)
        table.writerows(data)
    LEAN.write_text(lean_data(data), encoding="utf-8", newline="\n")


def require(condition, *data):
    if not condition:
        raise ValueError(data)


def replay():
    """Check every integer loss and hole count, using the unshortened energy."""
    with TARGET.open(encoding="ascii", newline="") as source:
        rows = csv.reader(source)
        require(tuple(next(rows)) == HEADER, "header")
        data = [tuple(map(int, row)) for row in rows]
    expected = [(m+k, m, k) for m in range(151) for k in range(151)
                if 120 <= m+k <= 150 and 3*k <= m < 4*k+14]
    require(sorted(row[:3] for row in data) == sorted(expected), "scope")
    require(LEAN.read_text(encoding="utf-8") == lean_data(data), "Lean table")
    audit_rows(data)


def audit_rows(data):
    """Check the loss and restoration witnesses in a supplied domain."""
    positive = losses = holes = 0
    for n, m, k, w, M, H, s in data:
        if w == 0:
            require((M, H, s) == (0, 0, 0), n, m, "zero")
            continue
        positive += 1
        require(w > 0 and w % 3 == 0 and 0 <= 2*M < H <= m and s in (0, 1),
                n, m, "parameters")
        f = n-(6 if n % 3 == 0 else 4)
        G = min(2*f, 2*(w//3-1))
        d = m+k*(m+1-k)-f+w-3
        for y in range(m+1):
            losses += 1
            if y*(m-y) <= d and (m-y)*y <= G+2*(k+1)*y:
                require(m-y <= M or H <= m-y, n, m, "loss", m-y)
        for i in range(m+1):
            if i*(H-(k+1)-d//m) > G:
                continue
            u, l = m-i, k+i
            require(u*(u-i) > d, n, m, "closure", i)
            if 2*i*(u-i-k) > G:
                continue
            require(i <= s and u > M and u >= 4, n, m, "outliers", i)
            for r in range(u*M//(u-M)+1):
                holes += 1
                # A violation needs C + 2D' <= (3l+3)r.
                cap = min(d, ((3*l+3)*r-u*l+l*l+9*u+3*l-13)//2)
                if cap < max(0, r*(u-r)):
                    continue
                # The RHS of the Cauchy energy inequality is increasing up to
                # D' = r*u^2/(u+r). Check it without taking square roots.
                require(cap*(u+r) <= r*u*u and
                        2*r*u*u*cap-(u+r)*cap*cap < u*u*r*r*(u-M),
                        n, m, "energy", i, r)
    print("PASS deep cut", len(data), "rows", positive, "positive",
          losses, "losses", holes, "hole counts")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="rebuild the table")
    if parser.parse_args().write:
        write()
    replay()
