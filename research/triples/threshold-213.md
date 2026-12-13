# Forced doubles and the conditional threshold 213

The [entry theorem](orchard_213.lean) adds $213\le n\le215$ to
[216](threshold-216.md). The [quadrilateral edge lemma](forced-edge.md)
uses the same two determinants as at 219. Its
[price calculation](edge-prices.md) gives, for $\delta=2[3\mid n]$
and $Q=n-\delta$,
$$
 \overline J_9\le165Q/2-603-312t_4-65X,\qquad
 H_p=n^2-8n+34-(19n/2-71)p+(7+19p/2)\delta .
$$
Write $J_2=165Q-1206$. The implications from a real arrangement
and the realisation of the lower construction are still hypotheses.
See the [audit](geometry-audit.md).

## Restoring the cross pairs

Use [the pivot prices](threshold-258.md#different-numbers-of-positions-at-the-two-types-of-pivot)
at $132\le A\le160$. Write $z$ for the number of nontriple cross
pairs, $g$ for the ordered nontriple internal pairs, $t$ for
exact triples with one internal point and $t'$ for those with
two. With $k=n-A$ and $L$ the pure internal directions,
$$
 Ak=2t+2t'+z,\qquad A(A-1)=L+2t'+g .
$$
Thus $S=Ak-2t+g$ gives the identity
$$ L+S=A(A-1)+z. $$
A line richer than a triple contributes all its corresponding
pairs to the nontriple counts. In the [summed payment](orchard_scale_cost.lean)
the letters $L,S,g,z$ are the sums over both systems, so
$L+S=2A(A-1)+z$ there.

Put $U=k(A-k+1)$ and $W=r(A)+120$ as in the [ranked payment](ranked.md).
Using $g+2z\le2(Q-4)$ in each system, the coefficient of $z$
in the upper estimate for the remaining bill is now
$1/8-135/W\ge0$. Keep $z\le Q-4-g/2$. This gives
$$
 \overline O+\overline\nu/2\le
 \frac{(4J_2+Q-4-8Ak)W-1080(A(A-1)+Q-4)}{9(W-120)}-U.
$$
Here $O$ counts the pure exterior directions and $\nu$ the
missing pure internal directions in the path estimate. At
$(214,160)$ dropping $z$ from the identity would give
$3044/939$, which fails to exclude this size. Keeping it gives
$-15856/939$, the largest right hand side in this interval.
The [independent check](audit_chain_range.py) uses the unscaled
rate and verifies the sign of the eliminated coefficient.

## A smooth size of at least 161

Use the [216 comparison](threshold-216.md#smooth-size-at-least-161)
with the new cover, retaining the weaker $L+S\ge m(m-1)$
for $m=n-k$. The two bounds are $\lceil(662Q-4832)/9\rceil$
through $k=54$ and $2(661Q-4828)-k(m-k+1)$ thereafter. At
$k\ge4$ there are 21 uniform cases, one price exclusion and
128 remaining cases with $10\le k\le53$.

Use $M=\min(119-k,\lfloor(m-9)/2\rfloor)$. For $M<x<m-8$
the [two rectangles](threshold-237.md#removing-just-the-diagonals-that-occur)
leave 78 losses with $161\le m\le166$, $102\le x\le110$ and
$51\le y=m-x\le63$. Use the [folded argument](threshold-222.md#a-dominant-smooth-cubic)
with $h=100$, $131\le h_0\le136$ and the same bounds on the
populations as at 216. In fact a class using more than $h_0$
positions leaves fewer than $\lceil y/2\rceil\le32$ others.
Use $c=4J_2-8mk$ in the [two costs](threshold-225.md#large-smooth-sets).
The [independent payment](audit_fold.py) gives least slack
$4562/3$ at $(n,k,x,b)=(214,52,107,231)$.

For the [reinsertion](threshold-237.md#reinsertion) keep six
outliers as before. The [integer check](audit_augment.py) uses
23,445 translations and 142,821 outlier and hole counts. Of
these 65,095 survive the energy comparison. The least direct
and endpoint margins are both 86 at $(213,10)$.

## Other sizes

For $120\le A\le131$ with $x\le42$ keep the [joint comparison](joint.md)
at price 38 with $H_{18}=n^2-179n+1312+178\delta$ and the
same allowances padded to 130. Through $A=126$ use
$$ 21e\le10T+\max(10248,500k-34000). $$
Here $87\le k\le95$. In the incidence proof take the same four
integers $l=1,2,3,4$. The $t_0=2$ bound $S_0\le84$ gives
$500S_0-15876t_0\le10248$. All $18\cdot17$ pairs including
$87\le k\le104$ are checked in [Lean](orchard_joint.lean).
For $127\le A\le131$ use the second comparison with $J_2$
above. The [direct check](check_mesh_range.py) has least
joint margin $29/21$ at $(213,122,167)$ with allowance 5,001.

The rough conic cap here is 111. In the [eight-unit comparison](components282.md#a-conic-cap-independent-of-the-older-prices)
put $n=213$. The endpoint values at 87 and 111 are 123 and
555. For the [remaining comparisons](threshold-258.md#the-remaining-interval-comparisons)
use first removal size 76, $k\le139$, $\Phi\le54$ and $9n<76^2$.
At reference 214 transfer $37(214-4)-84=7686$. The
[eleven new boxes](bands_scale.csv) have 20 rows. The
[per-size check](every-scale-n.csv) verifies 32,868 cases,
45,246 reserves and 1,257 positive quadratic comparisons,
with least positive demand $177/25$.
