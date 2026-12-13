"""Local comparisons for the five-column accounts. Only integer labels
and ray counts are tested. No point configurations or orders are searched.
"""
from fractions import Fraction as Q
from math import comb
import os

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

from check_six import L, cost, cycles, require
from check_contact import endpoint, reverse_endpoint
from audit_282 import cycles as other_cycles
from audit_range import cost as reverse_cost


def extra_labels():
    # At ordinary recognition a positive row is charged six directions.
    # Check the short complete orders even with no zero-weight exclusions.
    count = 0
    for n in (10, 11):
        for parity in range(2):
            for length in range(5, n):
                g = list(L.split_orbit(n, length, parity))
                h = [(6, i-d, i+d, i) for d in range(n-4, 3, -1)
                     for i in range(length-2, 0, -1) if (d-i) % 2 == parity]
                require(len(g) == len(h))
                require(not cost([(6, x, y, z) for _, x, y, z in g], 4500))
                require(not reverse_cost(h, 4500))
                count += 1
        g = list(L.one_run(n))
        h = [(6, j, i, i+j) for j in range(n-2, 4, -1)
             for i in range(j-4, 0, -1)]
        require(len(g) == len(h))
        require(not cost([(6, x, y, z) for _, x, y, z in g], 4500))
        require(not reverse_cost(h, 4500))
        count += 1
        require(cycles(n) == other_cycles(n))
        require(all(w <= 9*j for j, w in cycles(n).items()))
        require(endpoint(n) == reverse_endpoint(n))
        require(all(w <= 12*j and 3*w <= 2*j*j for j, w in endpoint(n).items()))
    # In a length-five run the three interior ranks load each of the
    # other two label sets by at most nine after an equal split.
    for n in range(10, 172):
        for parity in (0, 1):
            for gaps in (2, 4):
                h = [(i+d, i+n-d) for i in range(1, 4) for d in range(gaps, n-gaps+1)
                     if (i+d) % 2 == parity]
                for col in zip(*h):
                    require(all(col.count(x) <= 3 for x in set(col)))
        for col in zip(*[(j, i+j) for j in range(n) for i in range(1, 4)]):
            require(all(col.count(x) <= 3 for x in set(col)))
    # A five-term arithmetic segment of the folded order cannot wrap
    # with two pieces of size 2 and 3 either.
    for n in range(5, 172):
        require(not (3 % n == 0 or (2*(n-2)+1) % n == 0))
        require(sum((2*i+1) % n == 0 for i in range(1, n-1)) <= 1)
    print("Five columns, short models", count, "and two orders in both directions")


def assigned():
    # The first p pivots are internal. Each assigned internal pivot
    # contributes its coassigned degree, an assigned exterior pivot
    # contributes its internal partners. At a missing pivot count
    # the cross partners it does not see.
    count = 0
    for p in (1, 2):
        for mask in range(8):
            use = mask.bit_count()
            inside = (mask % (1 << p)).bit_count()
            outside = use-inside
            missed = (p-inside)*(3-p)+(3-p-outside)*p
            require(2*use <= 2+p*outside+(use-1)*inside)
            require(missed <= 6-2*use)
            require(2*use <= 4+2*(use == 3))
            count += 1
    for a in range(25, 115):
        for i in range(10):
            # Minimum j in each relevant bound is 1.
            require(3*i*(a-i)-i*(a-1) <= 27*(a-9)-9*(a-1))
            for s in range(a-i+1):
                require(i*s*a <= 9*(a-9)*(i+s))
    # At a recognised heavy column, an edge failing to end
    # in a light column uses an internal first row. Omitting an
    # internal pivot with two internal first rows loses at most two.
    for i in range(3):
        for j in range(3):
            for k in range(3):
                left = 4-i-j-2*(i == 2)-2*(j == 2)-2*k
                right = (i < 2)*max(0, 2-j-k)+(j < 2)*max(0, 2-i-k)
                require(left <= right)
    print("Mixed assignments", count, "and 27 first-row counts")


def rich():
    require(2*187//3 == 124 and comb(20, 2) > 187)
    worst = Q(10**6)
    for i in range(4, 20):
        require(3*i <= 2*comb(i, 2))
        saving = 171*comb(i, 2)+48*i-576
        cover = 305 if i == 4 else 64*comb(i, 2)
        for l in (Q(0), Q(11, 20)):
            each = max([0]+[(4*v-18+l*(2*v-9))/v for v in range(1, i+1) if i >= 5])
            off = 124-4-18+l*(191-4-9)
            spare = saving+l*cover-i*(off+191*each)
            require(spare > 0, i, l, spare)
            worst = min(worst, spare)
            require(9+l*(24-12) <= 18)
    print("Orders 4..19, least spare", worst)


if __name__ == "__main__":
    extra_labels()
    assigned()
    rich()
