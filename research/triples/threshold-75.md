# A conditional threshold of 75

Let $T$ count lines containing exactly three of $n$ distinct real
points and put $F(n)=\lfloor n(n-3)/6\rfloor+1$. The
[entry theorem](orchard_75.lean) rules out a numerical input for
every $n\ge75$. The real-plane upper bound still requires the
reduction of a violation to that input. Equality additionally
uses the [real cyclic construction](cubic.md). From 80 on we use
[the previous argument](threshold-80.md).

## Partition of the sizes

For $75\le n\le79$ suppose $T>F(n)$. The number of defective
unordered pairs is $e=\binom n2-3T\le f=n-4-2[3\mid n]$.
Take the [finite family](threshold-120.md#the-family-and-the-cut)
of integral cubics containing at least twelve smooth originals.
Write $m$ for its maximum size, zero when empty, and $k=n-m$.
A singular original does not count towards $m$. The smooth case
uses [the group bound](cubic.md). For $m\ge70$ and $k>0$ we have
$m\ge4k+14$ and can use [the quarter argument](quarter.md).

| $n$ | Closed scalar intervals | Primary class charges | Angular fibres |
|---|---|---|---|
| 75 | 0–57 | 58–60 | 61–69 |
| 76 | 0–54 | 55–59 | 60–69 |
| 77 | 0–57 | 58–61 | 62–69 |
| 78 | 0–60 | 61 | 62–69 |
| 79 | 0–60 | 61–63 | 64–69 |

Every integer $0\le m\le69$ occurs once in its row, including
the harmless formal values below twelve. The three columns contain
293, 16 and 41 pairs respectively. The [angular calculation](fibres-75.md)
applies to any cubic with the indicated size. Its two additional
arc tests retain the price of the extreme representatives and of
one pivot. Only $(76,60)$ needs the extra stabilizer argument.

## Common charges and smaller primary sizes

Use [the local prices and common stock](threshold-80.md#local-charges-and-a-projective-obstruction)
at $P=4p\in\{48,51,54,58,64\}$. The two extra columns of the
[boundary table](polyfan_curve.csv) have
$(X,E)=(35/52,851/52)$ at $51$ and $(-2/15,266/15)$ at $58$.
The [projective restriction](polyfan_peak.md) is used at 48.
The common Lean inventory now accepts six price columns on the
same stock, including 72 from the previous range. Its local
inequalities hold for all six by the same two price tables.
The scalar blocks here use five of them and those at 80–89
continue to use their original four.
Measure all bills and the required revenue $H$ in sixteenths.
A retained piece of $v$ vertices and $j$ chains contributes
$96v-4P(j-9)-672$, and the total is at least
$$H(n,P)=\lfloor16(n(n-1)-(2+X+4E)f+12E)\rfloor .$$
Use $D(a)=a(a-1)$ below 17 and $a(a-3)+6$ otherwise, as in
[the two partitions](threshold-80.md#two-partitions-and-one-incidence-matrix).
The sixfold internal count $L$ on a primary of size $m$ satisfies
$$ L\le U=\min(D(m),n(n-1)+f-3mk-w). $$
Take $w=0$ in the first column and charge each secondary using
$D(a)$. Impose the [nonclosed complete-pair test](path-bounds.md#the-complete-pair)
on the primary whenever the closed alternative fails. In particular
a full pair of size 52 at $n=76$ is excluded. The secondary table
can keep the earlier, weaker pair bound.

Use one incidence matrix and the same real parameter at all
prices as in the preceding argument. The [29 blocks](path_rows.csv)
contain 72 closed intervals. [The scan](orchard_path_scan.lean)
checks funding, endpoints and the scaled quadratic inequalities.
[The separate replay](audit_path.py) checks the quotient on the
whole of each interval including its possible interior extremum.
The [per-size report](every-path-n.csv) counts 1,105 distinct
comparisons with 19,026 occurrences. Its least demand is $1527/16$
and its least quotient slack is $879063/3400336$.

## A primary with few points outside

Use only $P=48$ in the middle column. The [middle table](path_middle.csv)
contains the loss rows, the path and class bounds, the two bills
and the required revenue. In 13 rows the
[translation-loss test](deep-cut.md) gives a positive $w$.
For six rows the primary charge uses the ordinary component
calculation at this smaller $U$. In the other ten rows the column
`length` bounds a path carrying an $AAA$ class, as proved by
[the real-order argument](segment.md). For example at $(77,61)$
the bound on that path is 56, a class has at most 300 vertices,
and two distinct classes together have at most 342.

### The class calculation

Outside the complete-pair alternative, let $A,S$ be the
[upper bounds for one and two classes](path-bounds.md). For $v\ge8$
let $r(v)$ be the least available projection count from the
[integer models](fan-labels.md), taking $r(v)=\infty$ if no
model allows that size or $v>A$. The same lower bound applies
to the number of chains in a piece. Each piece is contained in
one class. First take the minimum sum $g(v)$ of the fees
$192\max(0,r(x)-9)+672$ over partitions of $v$ into piece sizes $x$.
A class of size $v$ then has contribution at most $96v-g(v)$
and needs at least $v+r(v)+3$ distinct internal triples.
These enlarged sets for different classes are disjoint.

Maximise the sum of class contributions with total weight at most
$\lfloor U/6\rfloor$ and every pair of sizes adding to at most $S$.
Nonpositive contributions can be omitted. There is at most one
class larger than $S/2$. The [first calculation](path_bills.py)
adds the smaller sizes in increasing order with repeated copies.
A larger class of size $y$ can be added once the sizes through $S-y$
have been included. Single classes are tested separately.
The [second calculation](audit_path.py) recursively removes a largest
class, using at most $\min(y,S-y)$ for subsequent sizes. Both allow
the independent two-circle alternative.

[OrchardPath.Book.sum](orchard_path_pack.lean) proves that these
piece and class potentials bound any admissible list. Its `Correct`
input requires the one-step inequalities of the finite tables.
The functions maximising over all lists within each budget and
upper size bound supply such potentials, since adjoining a first
class leaves exactly the smaller budget and pairwise restrictions.

### Secondary curves and integer overlap

Retain only secondaries with positive contribution. On these rows
$15\le k\le21$. Every secondary has at most $k+9$ smooth originals
by the two-curve intersection bound. In original units the checked
upper prices for sizes at most 21 are zero. At sizes 22 through 30
they are $6,12,24,30,42,54,72,90,120$. Thus every retained
secondary has size at least 22. A single one is charged directly.

If at least two contribute, their sizes $a_i,a_j$ satisfy
$a_i+a_j\le k+27$ by inclusion and exclusion with the primary.
Every size is now at most $k+5\le26$, so the cost of one in
sixteenths is at most $96+144(a_i-22)$. For any $q\ge2$ of them
put $z=\sum_i(a_i-22)$. At a point write $l$ for the number of
these $q$ curves containing it as a smooth original. Count ordered
intersections to get $\sum l(l-1)\le9q(q-1)$. At most $9q$ of
the incidences are on the primary. Use the integer inequality
$l(l-1)\ge2tl-t(t+1)$ with
$$u=\lfloor9q/m\rfloor,\qquad v=\lfloor13q/k\rfloor$$
in place of $t$ on and off the primary, respectively.
The checks give $u\le v$ and $v>0$. Charging the full $9q$ at
the lower slope gives
$$
 2vz\le D_q=9q(q-1)+mu(u+1)+kv(v+1)-18qu-26qv.
$$
At $q=32$ this is negative whenever two positive rows are possible,
so even a larger family is excluded by taking just 32 members.
For $2\le q<32$ and $D_q\ge0$ use the cost cap
$96q+144\lfloor D_q/(2v)\rfloor$. The
[overlap proof](orchard_overlap.lean) derives all these incidence
inequalities directly from the binary matrix. For instance at
$(76,55)$ this charges at most 144 original units for all secondaries,
against demand $18423/16-966=185+7/16$.

In every middle row the two upper bills sum to less than the
required revenue. The least gap, at $(75,58)$, is
$(19191-18336-672)/16=183/16$.

## Verification and handoff

From the directory containing `triples/` run
`python -B triples/verify_75.py`. Use `--skip-flows` if the same
label allocations have already been checked at 120. The script
also compares both charge algorithms for both roles at all five
prices, 2,930 comparisons across the lower column. Use
`python -B triples/verify_lean.py` for the full numerical build.

The [entry](orchard_75.lean) imports the previous threshold.
[OrchardPath.Input](orchard_path_scan.lean) requires a common
family in the first column, a primary with its contributing
secondaries in the middle, or an angular pattern in the last.
The numerical scans in these three branches are kernel proofs.
The remaining obligations include the geometry of the arrangement,
the local price reductions and finite cost certificates, the
real cubic group, the projection and character arguments and the
lower construction. In particular the reduction to `Input75`
is still an explicit hypothesis of both conditional theorems.
The [review guide](geometry-audit.md) identifies their interfaces.
