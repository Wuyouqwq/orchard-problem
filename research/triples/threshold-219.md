# A forced double flag at 219

The [entry module](orchard_219.lean) adds $219\le n\le221$
to the [argument from 222](threshold-222.md). The change is
local to the strip beside an ordinary triangle. The
[determinant identities](orchard_flanks.lean) force the opposite
exterior triples on its two sides to agree on collinearity.
By the [incidence argument](flanks.md), at least one of two flags
is then double. This gives additional savings on the supporting
singletons, including in the case of two claims at a common vertex.

Write $\delta=2[3\mid n]$ and $Q=n-\delta$. The
[revised prices](flank-prices.md) give
$$
 \overline{J_9}\le85Q-625-323t_4-68X,\qquad
 H_p=n^2-12n+62-(19n/2-71)p+(11+19p/2)\delta .
$$
In particular $J_2=170Q-1250$ bounds the sum of the two prices
and $H=H_{18}=n^2-183n+1340+182\delta$ is the new demand at 18.
The [geometric review](geometry-audit.md) separates the real
incidence assumptions and witness from the numerical conclusion.

## A dominant smooth cubic

For $m=n-k\ge161$ use the [same two pivot estimates](threshold-222.md#a-dominant-smooth-cubic).
Through 185 use $W=r(m)+120$ with
$r(a)=\lceil(414a-3675)/50\rceil$. Keep the earlier rate above
185. With $U=k(m-k+1)$ the budgets in the two comparisons are
$\lceil(682Q-5008)/9\rceil$ for $k\le54$ and
$2(681Q-5004)-U$ otherwise. For $k\ge4$ there are 39 uniform
cases and ten further price exclusions. All 119 remaining cases
have $m\ge164$ and $16\le k\le56$.

Use $M=\min(124-k,\lfloor(m-9)/2\rfloor)$. For an intermediate
loss $M<x<m-8$ put $y=m-x$. The two rectangle tests
$xy\le D$, $(x-2k-2)y\le g$ leave 202 cases, all with
$164\le m\le172$. The [same gap and folded bound](orchard_peak.lean)
apply with $h=100$ through 167 and 101 thereafter,
$h_0=\max(2m-2h+3,m-\lceil y/2\rceil)$ between 133 and 145,
and $B=117$. Use $c=4J_2-8mk$ and the same rate
$\max(R_3,r(h_0))$ as at 222. The independent check of every
possible path count gives least margin 1,028 at
$(n,k,x,b)=(220,54,110,250)$. The [population audit](audit_fold.py)
still covers 31,661 pairs and 612,078 triples.

In the retained coset case use [reinsertion](threshold-237.md#reinsertion)
as before. The [integer audit](audit_augment.py) tests 21,975
losses and 134,195 outlier and hole counts. Of these 68,569
survive the energy test. The least direct margin is 1,130 and
the least endpoint margin is 487 at $(n,k,s,r)=(220,56,6,86)$.

## Other smooth sizes

For $137\le A\le160$ the [shared price](threshold-225.md#one-distinguished-class)
excludes all cases. The least deficit is $119257/9549$ at
$(n,A)=(220,137)$. For $120\le A\le136$ with $x\le42$ on a
second curve use the [joint bound](joint.md) with the new $J_2$
and $H$. Its three rows now apply as follows.

| Largest smooth size $A$ | Price | Comparison |
|---|---:|---|
| 120–129 | 38 | Distinct pivots, $90\le n-A\le101$ |
| 130–134 | 38 | Shared path count and pure directions |
| 135–136 | 32 | Shared path count alone |

These choices keep every use of the secondary incidence cap in
$90\le k\le104$. The [Lean comparison](orchard_joint.lean) and
[direct calculation](check_mesh_range.py) give a least joint
margin of $5/7$ at $(n,A,J_*)=(221,123,165)$ with allowance
5,703. The [independent test](audit_chain_range.py) allows all
partitions of the chain counts. The allocation tables still use
the same 23,605 [integer models](ranked.md).

For the [remaining comparisons](threshold-258.md#the-remaining-interval-comparisons)
use removal size 77, $k\le144$, $\Phi\le54$ and $9n<77^2$.
The comparison at reference 220 transfers
$33(220-4)-72=7056$. The [15 new boxes](bands_scale.csv)
have 31 rows. The [per-size replay](every-scale-n.csv) checks
32,487 cases, 33,504 reserves and 2,274 positive quadratics
across the three sizes. Its least positive demand is $1963/25$.
