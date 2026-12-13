# Refinement by the rank of a pivot

This is a bound on one class before any exception deduction. It
applies both to original paths on an integral cubic and to their
[chains](chains.md). The inputs are the [integer labels](labels.md)
from a real arrangement with an original point off the cubic.
The geometric labelling and the real group law remain assumptions
of the numerical calculations.

For an integer $130\le a\le185$ put
$$
 r(a)=\left\lceil(414a-3675)/50\right\rceil,\qquad
 \rho(a)=r(a)/15 .
$$
Suppose the class uses at most $a$ smooth originals, counting all
positions on each participating full orbit and the lengths of the
participating runs on the others. A class using only one complete
orbit and nothing else is required to have order at most 119.
For $j$ paths or chains and $u$ recognised directions,
$$
 u\le\rho(a)j,\qquad 3u\le2j^2.
$$
The second bound is the [two-orbit comparison](threshold-249.md#complete-orbits)
and the three-set bound $2u\le j^2+3$ in the other models with
$j\ge3$ when $u>0$. With at most 47 positions on each of two
complete orbits one also has $u\le47j$.
For $133\le a\le141$ there is an additional bound $u\le38j+I_a$.

| $a$ | 133 | 134 | 135 | 136 | 137 | 138 | 139 | 140 | 141 |
|---|---|---|---|---|---|---|---|---|---|
| $I_a$ | 4840 | 5000 | 5100 | 5270 | 5370 | 5550 | 5640 | 5830 | 5920 |

## Why these certificates suffice

The [forward check](check_ranked.py) assigns 3,000 units for each
candidate triple, with 500 units representing one direction.
The capacity of one entry is $\lfloor500r(a)/15\rfloor$, or
$500\cdot38$ in the comparison with allowance. Only the latter
comparison may have a remainder, totalling at most $500I_a$ over
the entire class. Restrict the assignment to the actual triples
and charge only the entries that they use. The
[reverse calculation](audit_ranked.py) constructs the graphs again
and verifies flows in the other direction. These calculations use
every label sum and both parities, with reflection for the sum.
Neither needs the flow solver's claim of optimality.

1. **All orbits incomplete.** Concatenate the relevant runs, in
   a fixed order, into a line. Keep the actual integer sum and use
   three different sets of labels according to the rank of the
   pivot among the three positions. As in the
   [rank count](threshold-252.md#what-intermediate-overlap-does-to-a-class)
   the labels stay fixed through each path and cannot change at
   a join through a common end. The positions $1\le i<j'<k'\le a-2$
   have both gaps at least four. Pad at the end of the line if
   necessary. Subtracting $1,4,7$ gives three strictly increasing
   integers between 0 and $a-9$. The first computation uses the lower
   sums on the original positions. The second uses the upper sums
   on the shifted positions. Reflection and reversal of the labels
   give the same graphs. It is safe to keep the rows without any
   further cyclic restriction.
2. **One full orbit and a repeated partner.** With $P,Q,Q$ and $Q$
   complete, keep the length $l$ of the incomplete run and enlarge
   the order $N$ to $a-l$ in the
   [parity model](labels.md#2-two-cosets-pqq-with-q-complete-and-p-incomplete).
   All rows $1\le i\le l-2$, $4\le d\le N-4$ are allowed. Enlarging
   $N$ translates the third label $i+N-d$ by a constant, preserving
   every identification. With $P$ complete and just one repeated
   incomplete run, enlarge its length to $\lfloor(a-1)/2\rfloor$.
   The labels $i+j',i,j'$ still work.
3. **Two separate incomplete runs with a full orbit.** For lengths
   $x\le y$ use only $x+2y+1\le a$, since the order exceeds $y$.
   At fixed $x$ enlarge $y$ to $\lfloor(a-x-1)/2\rfloor$.
   Keep all the pairs of interior positions and their sum. In this
   and the preceding model, allowing rows even when no pivot can
   be deep only increases the required payment.
4. **Complete orbits only.** For one orbit check all three residues
   of the circular model for every active size through 119.
   For a pair take every order $12\le N\le a/2$ and use the
   [distance-three cyclic boundary calculation](tangent.md#two-complete-cosets)
   as in the [six-direction proof](threshold-282.md#six-directions-in-a-class).
   Test both inequalities at the minimum possible number of
   occurrences for the given users. Additional occurrences increase
   the right sides. No class with three distinct cosets and two
   complete ones has to be included, by the
   [projection argument](labels.md#why-three-distinct-cosets-cannot-have-two-complete-ones-here).

The same two-run models give a useful special case. Suppose the
repeated orbit $Q$ is incomplete with population $q$ and $P$ is
also incomplete. If the two $Q$ members are in one run, the ordered
ranks there and their sum identify the three entries. A fixed sum
of the two ranks determines the $P$ point by the group law and is
constant on its path. For two runs use the two ranks and their sum
as in case 3. The sign and run labels are fixed as before. Thus
$a\ge2q+1$ suffices even when the $P$ population is larger than $q$.

## Where the two restrictions enter

For $225\le n\le227$ a complete orbit used alone is closed under
completion, because one recognised triple has the required coset
sum. For $120\le b\le185$ and $l=n-b$ the zero-hole
[augmented margin](augmented.md#an-inequality-on-the-enlarged-real-configuration)
is $bl-l^2-9b-3l+13>0$, with minimum 3. This excludes such an orbit.

On a smooth set of size at most 141, **at most one class** can
use a pair of complete orbits of order greater than 47. In each
such pair the repeated orbit is on the oval, the other on the
odd component, and the unsigned step is the adjacent mesh step
on the oval by [projection from a repeated user](../../docs/descent/oval-review.md).
Let the orders be $N\ge M\ge48$. If the subgroups differ, the
intersection of two cosets on one component has size at most
$N/2$. Indeed, when nonempty it is a coset of a proper subgroup
of the order-$N$ group. The union on both components would have
size at least $N+2M\ge144$. For equal subgroups the cosets on
each component are disjoint or equal. One difference again needs
at least $3N\ge144$ points. When both agree, adjacency fixes the
unsigned step, and the repeated component fixes the multiset of
cosets. This is one class. In particular the two-cycle model is
not split again by a choice of colouring.
