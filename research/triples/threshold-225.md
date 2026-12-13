# A ranked class payment and the conditional threshold 225

The [entry theorem](orchard_225.lean) extends the
[228 route](threshold-228.md) to $225\le n\le227$. It uses the
same [two-sided payment](two-sided.md). With $\delta=2[3\mid n]$
and $Q=n-\delta$, the bounds are
$$
 \overline{J_9}\le175Q/2-641-346t_4-71X,\qquad
 H_p=n^2-15n+74-(19n/2-71)p+(14+19p/2)\delta.
$$
In particular $H_{18}=n^2-186n+1352+185\delta$.
The changes are on the integral cubic. We keep the positions of
incomplete orbits in their actual integer order, bound the number
of large complete pairs and use the order of the projection even
when some directions are missing. As before, the
[geometric reduction and the lower construction](geometry-audit.md)
are hypotheses of the real-plane conclusion.

## Large smooth sets

Let $m=n-k\ge161$. Keep the entirely smooth and uniform cases in
the [combined proof](orchard_branches.lean). In the
[cover comparison](threshold-258.md#different-numbers-of-positions-at-the-two-types-of-pivot)
use $W=r(m)+120$ through 185, with the
[rank price](ranked.md). Above 185 the earlier rate suffices.
As at 228 the budgets for $k\le54$ and $k\ge55$ are
$\lceil(702Q-5136)/9\rceil$ and $2(701Q-5132)-k(m-k+1)$ respectively.
With $k\ge4$, 57 cases are uniform, 19 fail the price and the 110
remaining cases have $22\le k\le59$ and $m\ge167$.

Use $M=\min(128-k,\lfloor(m-9)/2\rfloor)$ and the
[two rectangles](threshold-237.md#removing-just-the-diagonals-that-occur).
For $M<x<m-8$ put $y=m-x$. The first two tests leave 387 overlaps.
Apply the [folded-pencil proof](folded.md) at all of them.
Let $b$ be the number of original paths, $\nu$ the number of
missing pure directions, $L$ the pure count and $S$ the mixed
and nontriple bill. Put
$$
 U=k(m-k+1),\qquad T=\max((x-2)y,U+\max(0,(x-2k-2)y)),
$$
$$
 c=4(175Q-1282)-8mk,\qquad
 P=\min(10(c+Q-4)-5U-85T,10(c-7T-U-(x-2)y)).
$$
Use the two costs at 237 and the new class rate $R/15$. Thus
$$720b+72\nu+70(S-T)\le P,\qquad
 m(m-1)-T\le L+S-T\le(R/15+8)b+3\nu+S-T.$$
The [kernel proof](orchard_peak.lean) checks $R+120\ge450$
and $(R+120)P<10800(m(m-1)-T)$. This excludes all intermediate
losses. The [independent payment](audit_fold.py) keeps every
permitted number of paths and gives least slack $1499/15$
at $(n,k,x,b)=(226,52,112,274)$.

For [reinsertion](threshold-237.md#reinsertion) the six-outlier
bound still holds. The [separate computation](audit_augment.py)
visits 20,478 translation losses and 124,026 outlier and hole
counts, of which 69,572 survive the original energy comparison.
The least direct margin is 2,102. The least relaxed endpoint
margin is 33 at $(n,k,s,r)=(226,59,6,88)$.

## One distinguished class

For $133\le A\le160$ use the [shared pure budget](threshold-243.md#the-smooth-sizes-143-through-150)
with $k=n-A$, $J_2=175Q-1282$ and $W=r(A)+120$. Put
$$
 d=9(W-120),\qquad
 R_*=\frac{(4J_2+Q-4-8Ak)W-1080A(A-1)}{d}-k(A-k+1).
$$
The [payment lemma](orchard_scale_cost.lean) needs only $W\ge1000$
to give $\overline O+\overline\nu/2\le R_*$. The payment excludes
$142\le A\le160$ with least deficit $5218/1103$ at $(226,142)$.

For $133\le A\le141$ and $x\le42$ exterior originals on a
second curve, keep $Z=n^2-3Ak-4-\delta$ and the
[mixed account](mixed.md). In each system let $j,w$ be the chains
and adjusted recognitions on the largest curve as at 243.
Let $M_0$ denote the recognised directions before the exception
deduction. Take $D_0$ to be the largest integer strictly below
$$ (21H_{18}-10Z-26R_*)/11,\qquad J=\lfloor(Z-D_0-1)/42\rfloor .$$
We show $w-38j\le D_0$. For $j>J$ use $w+4j\le Z$.
For $j\le J$ first upper bound $M_0-38j$ by dropping classes
of nonpositive excess at 38. This comparison leaves the actual
chain count in the mixed account unchanged.

Each remaining class on $i$ chains has at least 58 chains, by
$3u\le2i^2$. For a single class use the [allowance](ranked.md)
$I_A\le D_0$. With at least two, take the only possible pair of
complete orbits of order greater than 47 as the first class
if present, otherwise choose any. For this first class use
$$C(i)=\min(\lfloor2i^2/3\rfloor,\lfloor r(A)i/15\rfloor).$$
For all remaining classes together on $t$ chains use
$$C'(t)=\min(C(t),\max(47t,\lfloor(t^2+3)/2\rfloor)).$$
Indeed an individual class is bounded by $47t$ or the quadratic
bound on three sets of entries. Adding two quadratic bounds uses
the cross term. Adding a linear bound to a quadratic one is safe
because the latter has at least 58 chains. The bound $C$ is also
preserved by addition. For $t\ge58$, $C'(t)-38t$ is nondecreasing,
so it suffices to take $t=J-i$. The
[Lean proof](orchard_ranked.lean) checks
$C(i)+C'(J-i)-38J\le D_0$ throughout $58\le i\le J-58$.

Now price the pure budget at $10/21$ in each system. The other
curves have excess $e'$ with $7e'\le7Y+12O$ and $Y\le\nu$.
Therefore
$$
 21(w-18j+e')\le10Z+11D_0+11Y+26O .
$$
Average and use $11\overline Y+26\overline O\le26R_*$.
This contradicts the choice of $D_0$. The
[direct comparison](check_mesh_range.py) has least margin
$23908/33957$ at $(n,A)=(227,139)$. The
[independent audit](audit_chain_range.py) optimizes the sum over
partitions of each chain count with at most one large pair. Its
least slack is $4717/5397$ at $(n,A,j)=(226,133,212)$.

## Other smooth sizes and the interval checks

Use the [remaining interval proof](threshold-258.md#the-remaining-interval-comparisons)
with first removal size 80, $k\le147$, $\Phi\le54$, $9n<80^2$.
The [conic comparison](components282.md#a-conic-cap-independent-of-the-older-prices)
at 87 and 112 gives at least 123 and 63. At 131 and 132 with
$x\le42$ and zero repeat charge, the
[mixed reserve](threshold-267.md) may use $\rho(A)$ as an
additional upper bound on the ratio $w/j$. For price $p$ the
factor $(w-pj)/(5w+174j)$ is increasing in that ratio, so the
smaller of the two reserve bounds is valid.

Reference 226 transfers $30(226-4)-72=6588$. The
[25 new boxes](bands_scale.csv) have 43 rows. The
[per-size report](every-scale-n.csv) checks 31,344 cases,
33,588 reserves and 3,198 positive quadratics at the new sizes.
The least positive demand is $1122/5$.
