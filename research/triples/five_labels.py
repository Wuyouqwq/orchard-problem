"""Two independent integer allocations on the padded label sets for 180-191.

The two directions share the proposed ceilings only. No real configurations
or order types enter these graphs. A whole-contact row always costs six.
"""
import argparse
from collections import Counter
import csv
from pathlib import Path
import os

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

from check_ranked import models
from check_contact import circle_rows
from check_six import cost as direct, require
from audit_ranked import blocks, cost as backward

ROOT = Path(__file__).resolve().parent


def read():
    target = {}
    with (ROOT / "five_fees.csv").open(encoding="ascii") as f:
        rows = csv.reader(f)
        require(next(rows) == ["kind", "size", "rate500", "excess30"])
        for kind, width, rate, extra in rows:
            key = (kind, int(width))
            require(key not in target and int(rate) >= 4500 and int(extra) >= 0)
            target[key] = (int(rate), int(extra))
    require(set(target) == {("circle", 102), ("circle", 108)} |
            {("padded", a) for a in range(98, 160)})
    return target


FEES = read()


def run(reverse):
    stats = Counter()
    allocate = backward if reverse else direct
    name = "reverse" if reverse else "forward"

    def verify(key, label, rows):
        rate, extra = FEES[key]
        require(all(w == 6 for w, *_ in rows))
        require(allocate(rows, rate) == 0, name, key, label, "rate")
        require(allocate(rows, 15000) <= 500*extra, name, key, label, "price 30")
        stats[label] += 1

    # Including the smaller circles again at 108 avoids any padding assumption.
    for top in (102, 108):
        for a in range(13, top+1):
            for rows in circle_rows(a, reverse):
                verify(("circle", top), "circle", rows)
    for a in (range(159, 97, -1) if reverse else range(98, 160)):
        for label, _, rows in (blocks(a) if reverse else models(a)):
            verify(("padded", a), label, rows)
        if a % 10 == 0:
            print(name, a, dict(stats), flush=True)
    print("PASS", name, "models", dict(stats), "allocations", 2*sum(stats.values()))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--reverse", action="store_true")
    run(p.parse_args().reverse)
