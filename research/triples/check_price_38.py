"""Local check of the 4450 allowance at A <= 129.

Use the same 130-place padding as in ranked.md for the incomplete
grids. Keep the true order bound 64 for two complete orbits.
Only numerical class models are used.
"""
import os
for name in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[name] = "1"

from collections import Counter
from check_ranked import S, L, models, cycles, require
from audit_ranked import blocks, arc, cycles as reverse_cycles, cost as reverse_cost


def forward(rows, price):
    total = 6*S*len(rows)
    return total - L.allocate(rows, price, total, ("price at 38",))


def slopes(reverse):
    cost = reverse_cost if reverse else forward
    groups = blocks if reverse else models
    complete = reverse_cycles if reverse else cycles
    worst = Counter()
    used = Counter()

    def accept(label, w):
        worst[label] = max(worst[label], w)
        used[label] += 1
        require(w <= 4450*S, label, w)

    for n in range(13, 120):
        single = arc(n) if reverse else (
            [(6, i, j, k) for _, i, j, k in L.arc(n, r)] for r in range(3))
        for rows in single:
            accept("one orbit", cost(rows, 38*S))
    for n in range(12, 65):
        accept("two orbits", S*max(w-38*j for j,w in complete(n).items()))
    for name, key, rows in groups(130):
        accept("incomplete", cost(rows, 38*S))
    # The distinct bound on the order matters for this model.
    out = max(w-38*j for j,w in complete(65).items())
    require(out > 4450, "control at order 65", out)
    print("reverse" if reverse else "forward", dict(used),
          {k: (v+S-1)//S for k,v in worst.items()}, "order 65 control", out, flush=True)
    return worst, out


if __name__ == "__main__":
    require(slopes(False) == slopes(True), "allowance discrepancy")
    print("PASS price 38 at A <= 129")
