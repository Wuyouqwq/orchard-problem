# A larger coefficient for boundary curvature

Work under a violation of the orchard bound with $50\le n\le89$.
Use the dual arrangement, stars and pieces of
[the local calculation](fan-stars.md), with the refinements
[at three consecutive G neighbors](polyfan_close.md) and
[at boundary ears](polyfan_80.md). Put
$$
 f=n-4-2[3\mid n],\qquad
 e=t_2+\sum_{r\ge4}\binom r2 t_r\le f\le85 .
$$
In this range every support has at least sixteen vertices by
the [pair count](polyfan_split.md), since
$2N\ge n-1-e/5\ge32$. All high lines have size at most thirteen.
These bounds suffice for the earlier local tests, which use
fifteen vertices on a support, and for the chain argument,
which uses more than $13+2$.

We change the charges of boundary vertices and add one local
restriction. The other matching and one-sided counts are unchanged.

## Two regular vertices with an ordinary neighbor

Let the cyclic order at a regular vertex $D$ be
$$
 A,J,K,L,X,O
$$
with $A$ of type G, $J,K,L,O$ of type R, and $X$ ordinary.
Assume all six sectors are triangular. In particular $J,D,L$
are consecutive at $K$ up to reversal, with triangular sectors
between them. We claim that $K$ cannot also have the type GRRRXR
with all sectors triangular. Indeed the three consecutive R
neighbors would have to be the unique run of three in that word.

Write $B$ for the G neighbor, $Y$ for the ordinary neighbor
and $P$ for the remaining R neighbor at $K$. The two possible
orders, up to reversal, are
$$
 (B,J,D,L,Y,P),\qquad (B,L,D,J,Y,P).
$$
In either case $O,D,K,P$ are consecutive on a support. We use
the fact that a chain of at most five consecutive edges on a
support cannot revisit a vertex because there are at least
sixteen vertices on its projective circle.

In the first order the consecutive neighbors $X,D,K,Y$ at $L$
put $X,L,Y$ on one support. At $X$ the neighbors $O,D,L$ are
consecutive and $X$ is ordinary, so $O,X,L$ are on one support.
Similarly $L,Y,P$ are on one support. This gives the consecutive
chain $O,X,L,Y,P$. Its support agrees with the support of
$O,D,K,P$ at the two distinct points $O,P$, contradicting the
triangle $ODX$.

In the second order let $V$ be the neighbor of $O$ opposite $X$,
and $W$ the neighbor of $P$ opposite $Y$. The triangles at $D,K$
and the G stars of $A,B$ give the following consecutive neighbors,
up to reversal.

| Vertex | Consecutive neighbors |
|---|---|
| $O$ | $X,D,A,V$ |
| $P$ | $Y,K,B,W$ |
| $A$ | $V,O,D,J$ |
| $B$ | $W,P,K,L$ |
| $J$ | $A,D,K,Y$ |
| $L$ | $B,K,D,X$ |
| $X$ | $O,D,L$ |
| $Y$ | $P,K,J$ |

For example the triangles on $OD$ give $X,D,A$ at $O$.
The next letter is $V$ by opposite rays. The sector $AOV$
is a triangle since $A$ is G. This gives $V,O,D,J$ at $A$.
The triangles $ADJ,DJK,KJY$ give the order at $J$.
The reflected triangles give the other entries.

The table yields two chains on supports,
$$
 V,A,J,Y,P,W,\qquad W,B,L,X,O,V .
$$
Every interior vertex of each chain sees the previous and next
vertices on opposite rays. The two chains have distinct endpoints
$V,W$, so they lie on the same support. It contains $O,P$ and
therefore agrees with the support of $O,D,K,P$. This again
contradicts $ODX$. This proves the claim in both orders.

### The +fork entry

At a regular center of the displayed type GRRRXR with all sectors
triangular, add one **+fork**. At any other R center subtract one
per triple of consecutive R neighbors with the two intervening
sectors triangular. At $D$ the indicated $K$ is unique, and at $K$
the triple centered on the ray to $D$ gives the required subtraction
by the preceding claim. Each subtraction identifies its possible
claimant. The total is therefore nonpositive.

## Changing the boundary charges

For $9\le p\le24$ take $u=p-7$. At R and at an inactive G charge
six as before. Charge zero at an interior G. For a live boundary G
whose original run has length $r$, charge $p+u(r-4)$, then deduct
$d_r$ on each original boundary edge to an inactive end, where
$$
 d_3=\tfrac12,\qquad d_4=(p-6)/2,\qquad d_5=u .
$$
A boundary vertex has at most two such deductions, so its remaining
charge is at least six for $r=3,4$ and at least seven for $r=5$.
This already pays for all components with one or two faces.

In a component with at least three faces let $d$ be the number
of original ears. Write $v,j,P,\chi$ for the retained vertex count,
chain parameter, boundary length and Euler characteristic.
The [curvature identity](fan-stars.md#delete-the-one-face-ears)
gives $\sum_{\rm live\ boundary}(r-4)=2d-6\chi$.
Thus the charge on the live boundary before deductions is
$pP+2ud-6u\chi$. At most two deductions, each at most $u$,
correspond to each ear. The net is at least $pP-6u\chi$.
Using $j=P+3\chi$ and $\chi\le1$, the remaining signed amount
for this piece is bounded above by
$$
 6v-pP+6u\chi=6v-pj+(9p-42)\chi\le 6v-pj+9p-42 .
$$

**Pieces with at most seven vertices can be omitted.** In the
absence of an interior G the individual charges already suffice.
An interior G requires six distinct retained neighbors and hence
$v\ge7$. When $v=7$ these are all the other vertices. Their only
edges are the six sides of the surrounding hexagon. Indeed two
neighbors at distance two around the center share no support,
by the nine distinct supports of its G star. Opposite neighbors
share only their radial support, on which the center lies between
them in two consecutive edges. The other arc of that support is
too long to be an edge. The piece therefore has twelve edges,
$j=9$, and $6v-pj+9p-42=0$.

## Prices and scope

The [price table](polyfan_curve.csv) uses $A_p=3p-1$.
Interpolate the entries linearly between the following rows.
The first row of the CSV stores $4p$.

| $p$ | $X_p$ | $E_p$ |
|---:|---:|---:|
| 9 | $-3$ | $17$ |
| 10 | $-3$ | $17$ |
| 11 | $-3$ | $17$ |
| 11.25 | $-3$ | $17$ |
| 11.5 | $-3$ | $17$ |
| 11.75 | $-3$ | $17$ |
| 12 | $-33/16$ | $269/16$ |
| 12.25 | $-31/32$ | $531/32$ |
| 12.5 | $9/80$ | $1311/80$ |
| 12.75 | $35/52$ | $851/52$ |
| 13 | $14/13$ | $213/13$ |
| 13.25 | $325/272$ | $2245/136$ |
| 13.5 | $43/45$ | $1507/90$ |
| 14 | $37/90$ | $3103/180$ |
| 14.5 | $-2/15$ | $266/15$ |
| 14.75 | $-35/104$ | $3737/208$ |
| 15 | $-19/52$ | $1889/104$ |
| 16 | $-25/52$ | $1971/104$ |
| 18 | $-7/8$ | $247/12$ |
| 20 | $-11/8$ | $89/4$ |
| 21 | $-79/40$ | $116/5$ |
| 22 | $-109/40$ | $121/5$ |
| 23 | $-139/40$ | $126/5$ |
| 24 | $-4$ | $131/5$ |

For each high line of size $4\le r\le13$ take
$V_r=\lfloor r(89-r)/2\rfloor$. For $8\le v\le V_r$ use
the [same chain bound](polyfan_close.md#the-resulting-prices)
$j\ge j_0(v,r)$ and compare
$$
 V_r\max(0,6v-pj_0+9p-42)
 \ \le\ v\left((X_p+4E_p)\binom r2+4E_p(r-3)-2rA_p\right).
$$
The minimum margin after dividing by $v$ is $813/20$ at
$(p,r,v)=(24,6,8)$. This pays for the reducible pieces
by summing the retained sizes on each chosen high line.
All the inequalities interpolate, including the comparisons
with zero and with the affine signed amount separately.

Consequently the [original summation](fan-stars.md#from-local-charges-to-an-integral-curve-demand)
gives
$$
 \sum_{\substack{\rm integral\ pieces\\v\ge8}}
 (6v-pj+9p-42)\ \ge\ n(n-1)-(2+X_p+4E_p)f+12E_p .
$$
One may omit additional pieces with nonpositive summand.
This is the local input. Bounding the remaining sum from above
requires separate information about the integral cubics.

## Integer checks

Run both checks from the repository root.

```text
python -B triples/polyfan_curve.py
python -B triples/polyfan_curve_audit.py
```

The [first check](polyfan_curve.py) uses the earlier star
generator and reclassifies the deductions. It checks 156,888
local inequalities. The [second check](polyfan_curve_audit.py)
reads the CSV directly, rebuilds all orientations, verifies
1,579,944 local inequalities and checks the two path tables.
Both perform 79,440 high-line comparisons with separate
minimizations. The generation of candidate prices is optional.
The geometric arguments and the matching of entries remain
outside these arithmetic checks.
