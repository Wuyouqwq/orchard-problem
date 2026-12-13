# A two-sided credit and the conditional threshold 228

For $228\le n\le230$ put $\delta=2[3\mid n]$ and $Q=n-\delta$.
The [entry theorem](orchard_228.lean) extends the
[231 route](threshold-231.md). The
[reduction from real configurations](geometry-audit.md) and the
realisation of the lower witness remain separate hypotheses.

## The two prices

Keep the six-direction inequality at 231 and use the
[two-sided credit](two-sided.md) for the cover. When the isolated
letter at a missing middle has a D flank, the additional demand
at the letter can arise in both directions. Two active proposals
force a four-letter block. Its remaining middle credit pays both
uses together. The [ray and request audit](audit_twins.py) checks
the charges and the possible double use. This gives, for
$18\le p\le27$,
$$
 \overline{J_9}\le175Q/2-641-346t_4-71X,\qquad
 H_p=n^2-15n+74-(19n/2-71)p+(14+19p/2)\delta.
$$
In particular $H_{18}=n^2-186n+1352+185\delta$.

## The large-cubic branch

Write $m=n-k\ge161$ and use $D,g_0$ for the two caps on failures
and internal nontriple directions as in the
[rectangle comparison](threshold-237.md#removing-just-the-diagonals-that-occur).
The budgets for $k\le54$ and $k\ge55$ are respectively
$\lceil(702Q-5136)/9\rceil$ and $2(701Q-5132)-k(m-k+1)$.
With $k\ge4$, 66 sizes are uniform, 30 fail the price and the
remaining 99 have $m\ge170$ and $25\le k\le59$.

Take $M=\min(128-k,\lfloor(m-9)/2\rfloor)$. With $M<x<m-8$
and $y=m-x$, the [independent check](audit_augment.py) leaves
230 intermediate overlaps after the first two tests. All of them
use the tighter estimate. The [kernel scan](orchard_diagonal.lean)
allows the following slightly larger range.
$$
 170\le m\le182,\quad 50\le y\le74,\quad m-2y\ge34,\quad
 4D+1100<m^2,\quad D<78(m-78).
$$
Also $D<77(m-77)$ when $m=170,171$.

Apply the [class argument](threshold-231.md#the-large-cubic-branch).
The changes to its endpoints are as follows.

* Two complete orbits still have $N\le78$ by
  $2N\le\max(2y,m-\lceil y/2\rceil)$. A single closed orbit
  with $N\ge145$ leaves $25\le s=m-N\le37$, contradicting
  $s(N-s-k-1)\le g_0\le2(Q-4)$.
* At $m=170,171$ a single incomplete run has length at most 153.
  A longer one gives a step of loss at most $m-153$. By the gap
  above and $76+(m-153)<m-76$, every power has loss at most 76.
  The exceptional translation lies outside this subgroup and
  would have $y\le2(m-154)<50$. The rank bound is therefore at most
  $\lceil3\cdot145^2/4\rceil=15769$, less than
  $C_1=\lfloor3(m-7)^2/5\rfloor+3\ge15944$.
  Use the same length limits as at 231 for larger $m$.
* With two separate runs the limit of 118 usable entries still
  applies. For $P,Q',Q'$ with populations $p,q$ and one orbit full
  use the same test for $s=m-p-q$. When $q>p$ the bounds
  $s\ge20$ or $2p\le y$ suffice in $3(p-2)(q-7)+3$.
  For $q<p$ at the new endpoints we have
  $q\le\max(74,\lfloor(m-21)/2\rfloor)\le75$, giving
  $3(q-5)(q-6)\le14490$. Both fit $C_1$. The
  [population check](audit_diagonal.py) also works directly
  with the ordered failure counts.

In the [two-price comparison](threshold-237.md#combining-the-charges)
take $c=4(175Q-1282)-8mk$. In the tighter case up to $m=176$
use $B=255,\ \Gamma=13400,\ \rho=82$. Above this use the
earlier tighter window. For the general window use
$\Gamma=\max(13403,14600+150(m-180))$ throughout.
The [independent partition check](audit_diagonal.py) gives
least slack $1339/3$ at $(n,k,x,b)=(229,56,114,252)$.
After excluding these overlaps there are at most six outliers.
The [reinsertion check](threshold-237.md#reinsertion) visits
18,611 translation losses and 110,437 outlier and hole counts.
The unrelaxed energy test leaves 63,862 pairs. The least direct
margin is 2,561 and the least endpoint margin is 949.

## Sizes through 160

Use the [two-system inequality](threshold-243.md#compare-the-two-systems)
with $J_2=175Q-1282$. The payment excludes $143\le A\le160$
with least deficit $7751/261$ at $(n,A)=(229,143)$.
For $136\le A\le142$ and $x\le42$ the
[direct check](check_mesh_range.py) gives margin at least
$13393/12222$ at $(230,137)$. The separate partition calculation
gives least slack $117699/5642$ at $(229,142,169)$.
For the [remaining comparisons](threshold-258.md#the-remaining-interval-comparisons)
use first removed size 84, $k\le146$, $9n<84^2$ and $\Phi\le54$.
The first [conic comparison](components282.md#a-conic-cap-independent-of-the-older-prices)
at 87 and 112 gives at least 123 and 898 respectively.

Reference 229 transfers $30(229-4)-72=6678$. The
[ten new boxes](bands_scale.csv) have 22 rows. The
[per-size audit](every-scale-n.csv) checks 29,820 cases,
37,596 reserves and 1,509 positive quadratics at the new sizes.
The least positive demand is $858/5$.

## Collecting the smooth cases

The [combined proof](orchard_branches.lean) accepts a separate
alternative for a set entirely smooth on one cubic, including
the deletion count, and another for a small complement with the
uniform loss and energy inequalities. Outside those cases the
intermediate translation and reinsertion witnesses use the
diagonal test through 239, the density test for 240–251, the
augmented test for 252–266 and the near test thereafter.
In the last case the complement is at most $n-161$ through 281
and at most 102 after that. From 559 this last bound already
implies the small-complement hypothesis. Lean checks the numerical
exclusions, including the transition between the ranges. The
geometric proof must still supply the actual counts, the indicated
alternative and any hypotheses of its class comparison.
