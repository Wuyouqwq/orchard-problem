# A long progression on an integral cubic

Suppose a configuration violates the proposed orchard bound and let
$A$ be all $m$ smooth originals on one real integral cubic. The
[column aaa_max](deep_cut_ap.csv) bounds the length of **every**
arithmetic progression of distinct points of $A$, in the group of the
smooth locus. This includes the noncircular single-segment classes in
[the rank model](fan-labels.md#actual-segments-and-classes). Neither
the order of the step on a real circle nor the absence of intervening
originals is assumed.

Use the [integer test](deep_cut_ap.py) by importing
`bounds()` and taking `bounds().get((n,m),m)`. The table covers
$96\le n\le119$ and $67\le m$ below the listed starting sizes in the
[large cubic test](deep_cut_96.md). The upper endpoint is just a table
boundary. The argument does not use the large cubic test.

## Order and the positions in the progression

Put $k=n-m$, $f=n-4-2[3\mid n]$, $e=[2\mid n]$.
There are at most $f$ defective unordered pairs, whose lines are
not exact triples. The full defect degree of every point is at least
$e$, by parity. Thus the sum of full defect degrees on $A$ is at
most $G=2f-ke$.

Extend a progression at either end within $A$ with the same step
until it has maximal length subject to this extension. Write
$S=\{x+i\delta:0\le i<s\}$ for the result and $d=s-1$.
For every tested length the calculation checks
$$ s(s-1-(n-s))>2f-e(n-s). $$
Thus there is an exact triple in $S$, since an original outside $S$
can account for at most one partner of a given point of $S$.
Writing $\kappa$ for the collinear sum gives
$\kappa=3x+\sigma\delta$. The coset $P=x+\langle\delta\rangle$
is closed under completion. Let $U=A\cap P$,
$u=|U|=m-y$, $0\le y\le m-s$.

A smooth outlier of $A$ can complete at most $y$ pairs with $U$
to a third point of $A$, by closure and uniqueness, and has at most
$k$ further exact partners in $U$. Consequently
$y(m-2y-k)\le f$. Let $B$ count both orders of the pairs of $U$ on
exact triples with one point outside $U$. Such a third point is off
the cubic, by closure and the degree of the cubic. Counting cross pairs
and using at most $\binom{n-u}{2}$ exact triples with two points outside
$U$ gives $B\ge(n-u)(2u-n+1)-f$.

If the order $q$ of the step is finite, we use
[the grid count](pencil-grid.md) **at each**
exterior original $X$. For $T_X$ marks from $U$ at $X$ this is
$$ 2tT_X\le q+6t+t(t-1)(t-2),\qquad t=5,6. $$
Here $q\ge u\ge s\ge56$. Even on two components an occupied component
has more than 18 positions. These hypotheses suffice for the short
increments there. The only other geometric input to this test is the
group law and the degree of the cubic.

Some exterior point has at least
$b=\lceil((n-u)(2u-n+1)-f)/(2k)\rceil$ marks when $b>0$.
The program takes the minimum of
$\max(u,10b-90,12b-156)$ over the admissible $y$.
Call this lower bound $q_{\min}$. It proves an exclusion only if
$q_{\min}>s$, so positions $-1,s$ are absent by maximal extension.

Use the least nonnegative $\sigma$ at finite order and the literal
sum at infinite order. Reversing the progression permits
$0\le\sigma\le\lfloor3d/2\rfloor$. Indeed if the least sum is larger,
$3d-\sigma$ after reversal is already in this range. For a literal
sum $t$, the number of partners of $i$ in **distinct-point**
collinear triples of $S$ at that sum is
$$
 \max(0,s-|v-d|)-[0\le v\le2d,\ 2\mid v]
 -2[0\le t-2i<s]+2[t=3i],\qquad v=t-i .
$$
This deletes the three diagonals by inclusion-exclusion. Subtract the
counts for all admissible sums $t$ from $s-1$ to form $p_i$. A
necessary test is
$$ \sum_{i=0}^{d}\max(e,p_i-(n-s))\le2f-e(n-s). \tag{1} $$
The preliminary total count uses the same inequality without the
maximum.

For at least two possible sums the orders range from
$\max(q_{\min},\sigma+1)$ to $3d-\sigma$. Sum over all
$t=\sigma+jq\le3d$, $j\ge0$. For just one sum, check each order
from $\max(q_{\min},3d+1-\sigma)$ to $2d$ separately. All larger
orders, including infinite order, form a single case with
$q\ge q_0=\max(q_{\min},3d+1-\sigma,2d+1)$.

## A degree test with selected rows

Let $W=A\setminus S$, $r=m-s$. For any selected index set $J$
in $S$, charge the full degree of every point of $S\setminus J$
at $e$. At $i\in J$ the lower bound before counting any additional
collinear triples on $A$ is $p_i+r-k$. For $w\in W$ it is $m-1-k$.
These follow by allowing $k$ smooth-original partners on exact
triples with third point outside $A$. Each additional collinear
triple of $A$ reduces the lower bound by two per participating
point of $J\cup W$. Counting even triples obstructed by a fourth
original can only increase that reduction. The necessary total
reduction is therefore at least
$$
 T=se+\sum_{i\in J}(p_i+r-k-e)+r(m-1-k)-G . \tag{2}
$$

Construct candidates for $W$ as follows. Each pair of indices of $S$
of sum $t\in[0,2d]$ can only complete at the position $w=\sigma-t$.
At fixed order take residues and group equal positions. In the case
$q\ge q_0$ keep literal integers, since different positions are
incongruent. Omit positions $-1$ through $s$ in the respective
notation. At large order an extra position can conceivably be
impossible after reduction modulo $q$, which just enlarges the
candidate list. Add $r$ different anonymous candidates of weight
zero for points not represented, including those outside $P$.
Thus actual $W$ injects into the candidate list.

The weight $F_w$ is the sum of $1+2[i\in J]$ over the indices $i$
in a distinct pair of $S$ completing at $w$. Each $i$ occurs at most
once per $w$. This pays exactly $2+2|J\cap\{i,j\}|$ for a triple
with two indices $i,j$ of $S$ and $w$ in $W$.

For each pair $w,v$ of candidates put an upper payment $E_{wv}$
on its edge. Give any anonymous endpoint payment six. For two
labelled candidates let $z=\sigma-w-v$, reduced at fixed order.
If $z\in S$ in index notation, pay $4+2[z\in J]$. This handles
a triple with one point in $S$. For triples entirely in $W$ we
need only pay six across all three edges. Give three units to
each of the two edges incident with a farthest point, using the
following upper bounds. A triple involving an anonymous point
is already covered by the two edges incident with it.

* At fixed order, rank the labelled candidates by the ordered pair
  $(\min(w-d,q-w),w)$. Pay three when $z$ is a candidate of rank
  strictly below the higher endpoint rank, zero otherwise.
* In the case $q\ge q_0$, rank by distance from $[0,d]$ without a
  tie break. Let $M$ be the larger endpoint distance. Give six
  if $z<0$ and $z+q_0<s$, or if $z\ge q_0$. These cover any
  possible shift into $S$. Otherwise give three if any of
  $$ -M\le z\le d+M,\qquad z+q_0\le d+M,\qquad z-q_0\ge-M $$
  holds, and zero otherwise. This covers the case in which
  $z$ or a nonzero translate by a multiple of $q$ has distance
  at most $M$.

Uniqueness of completion ensures that an edge does not have to pay
two different triples. Thus for some selection of $r$ candidates,
$$ D=\sum_{w\in W}F_w+\sum_{\{w,v\}\subset W} E_{wv}\ \ge T. \tag{3} $$

## Integer upper bounds on (3)

Divide the labelled candidates into left and right, putting $w$ on
the left for $2w>d+q$ at fixed order and $w<0$ for the large-order
case. Anonymous vertices go on the right. Try all possible left
counts $a$ in $W$, selecting rows for (2) by
$$
 J=\{i:p_i>k+e+(r-2a)\eta_i\},\qquad
 \eta_i=\begin{cases}1&i\le\sigma-s,\\-1&\text{otherwise}.\end{cases}
$$
This is just a choice of a subset, and no optimality is needed.

First sum the largest $a$ left and $r-a$ right weights, adding
$6\binom{r}{2}$. This bounds $D$ from above. For $r\ge2$ also use
$$
 2(r-1)D
 =\sum_{w\in W}\left((r-1)F_w+
   \sum_{v\in W\setminus\{w\}}(F_v+(r-1)E_{wv})\right).
$$
For each fixed $w$, bound the inner sum by the largest terms on
each side, with the required number reduced by one on the side of
$w$ and $w$ excluded. Then sum the largest resulting brackets on
each side with the original counts. This is an upper bound even
if the selected neighbor sets disagree. An exclusion always uses
strict inequality against (3).

The number of candidates is at most $2s-1+r<200$ in the table,
$F_w\le3s$, and the edge payment is at most six. Signed 64-bit
integer sums suffice, including the negative diagonal placeholder
which can never be selected.

Run `python -B triples/deep_cut_ap.py` to check all 413 rows.
There are 78 improved rows and 1,085 excluded lengths. After (1)
there are 12,864 graph tests with 63,042 uses of the edge bound.
The check runs over all lengths strictly above each claimed cap,
including the longest possible extension. No assertion of attainability
at a cap is made.

The [second calculation](deep_cut_ap_audit.py) uses only the Python
standard library. It enumerates triples to build the incidence counts,
searches orders from below, and uses explicit neighbor lists and Python
integer sums. Run `python -B triples/deep_cut_ap_audit.py` to check
the same 1,085 lengths independently.
