# A quadrilateral price at p = 12

Use the notation and assumptions of
[the boundary calculation](polyfan_curve.md) for $50\le n\le89$.
Keep its charges at $p=12$, so $u=5$, $d_3=1/2$, $d_4=3$ and
$d_5=5$. The additional prices are
$$
 X_{12}=-42/11,\qquad E_{12}=373/22,\qquad A_{12}=35 .
$$
For a violation of the orchard bound this gives
$$
 \sum_{\substack{\rm integral\ pieces\\v\ge8}}(6v-12j+66)
 \ \ge\ n(n-1)-66f+\frac{2238}{11},
 \qquad f=n-4-2[3\mid n].
$$
For example the right side is $16582/11$ at $n=80$. The sum on
the left is a multiple of six, so it must be at least 1512 there.

## Two adjacent sectors at an ordinary center

In the e entries for RX edges keep all the existing distinctions.
For the following additional entries assign a code to each sector
at X.

* Use Q for failure.
* For a triangle with two R vertices use 0 for a G apex across
  their edge and 1 for a failure across their edge.
* Use D for every remaining triangular sector.

For each 0 add an entry **zz** at X with the unordered pair of codes
of the adjacent sectors. At the two R ends of the corresponding RR
edge these codes are both available, one at each end. Append to the
a entry at each end the adjacent code from its own side, after the
[far bit](polyfan_close.md#recording-the-far-failure-bit). For
example, if the triangle is $WXY$, the adjacent code at $W$ is
the code at $X$ of the other side of $WX$. This is visible at $W$
by the same rule as for its e entry. At the RR edge subtract the
zz entry of the appended codes. Allow Q precisely for an X bit
of one, and all three other codes for a zero bit. The refined a
entries still cancel and so do the zz entries.

## The second failure at an ordinary neighbor

Use the same claims and the same offers for defects at $a,c$ as
for [the +freeze entry](polyfan_close.md#the-freeze-and-freeze3-prices).
Give this new count the nonnegative price **+arctic**. Change
the remaining offers as follows.

Suppose the claim at $w$ is on a quadrilateral $w,b,h,X'$.
In the absence of side offers the extended cold test forces an
additional failure at $X'$. Its neighbors are $w,c,U',h$ in
order, with both sectors adjacent to $c$ triangular by the claim.
Thus the additional failure must be between $U'$ and $h$.

* If $h$ is not R, use an offer at $X'$. At every ordinary vertex
  with at least two failures offer one for every failed sector
  with exactly one R neighbor among its two bounding rays.
  Here the sector between $w$ and $h$ identifies the claimant.
* If $h$ is R, use an offer at $h$. At every R vertex, for each
  ray to an ordinary vertex flanked by two failures, offer once
  per R ray immediately next to it. At $h$ use the ray to $X'$
  and the adjacent ray to $b$. This identifies the quadrilateral
  and its opposite corner $w$.

Thus no offer is needed twice for this price. Longer faces are
paid for below.

## An ordinary corner and its three triangles

Consider a quadrilateral $F,W,X,Z$ with $X$ ordinary, its only
failure being this face. Assume $F,W,Z$ regular. Let $W,A,B,Z$
be the neighbors of $X$ with $A,B$ regular. The remaining sectors
give triangles $XWA,XAB,XBZ$. Write $V_1,V_2,V_3$ for the apices
across $WA,AB,BZ$ respectively from $X$, and $P,Q$ across $FW,FZ$
from the quadrilateral. We prove the following conditions
incompatible.

1. All five apices exist and are regular, and $V_2$ is G.
2. The indicated orders hold, with every successive sector
   triangular except the given quadrilateral and possibly the
   sector between $C,D$ at $F$.
   $$
   \begin{array}{c|cccccc}
   W&F&P&U&V_1&A&X\\
   Z&F&Q&U'&V_3&B&X\\
   F&W&Z&Q&D&C&P\\
   A&W&X&B&V_2&T_A&V_1\\
   B&Z&X&A&V_2&T_B&V_3
   \end{array}
   $$
3. In the orders
   $$
   \begin{array}{c|cccccc}
   V_2&T_A&A&B&T_B&L'&L\\
   T_A&V_1&A&V_2&L&M&K\\
   T_B&V_3&B&V_2&L'&M'&K'
   \end{array}
   $$
   the sectors $LT_AM,L'T_BM'$ are triangular. Here $T_A,T_B,L,L'$
   are regular by the G star at $V_2$. The indicated orders
   follow from the preceding triangles.

### Opposite rays at the five apices

Use the [square frame](ring.md#the-first-ring)
$$
 F=(0,0),\qquad W=(1,0),\qquad X=(1,1),\qquad Z=(0,1).
$$
The ordinary $X$ puts $A=(1+a,1)$ and $B=(1,1+b)$ with $a,b>0$.
Neither vertex can pass infinity, by the opposite side supports.
At infinity one would have $WA=FW$ or $ZB=FZ$, impossible by
the given orders at $W,Z$.

By opposite rays at $W,Z,F$, write
$$ U=(1,-u),\qquad U'=(-v,1),\qquad C=(0,-c),\qquad D=(-d,0) $$
with $u,v,c,d>0$. For finiteness, the consecutive neighbors
$C,F,W,U$ at $P$ give collinearity of $C,P,U$. Both $C,U$ are
bounded in their projective orders by the vertical point at
infinity, the intersection of the opposite vertical sides.
If one were infinite then $CU$ would be vertical through the other,
contradicting one of $CFP,UWP$ if the other were finite.
They cannot both equal the same point since they are opposite
neighbors at $P$. Reflect for $D,U'$.

The support $WA$ through $P$ has equation $x=1+ay$ and the
support $ZB$ through $Q$ has equation $y=1+bx$. Moreover
$P,F,Q$ are collinear. In the convex lift of $FWP$ the side
supports $FZ,WX$ bound $P$ strictly between the two verticals.
Indeed the interior has $0<x<1$ along $FW$ and cannot cross
either support. The two triangle sides to $P$ differ from the
verticals. Similarly $0<y<1$ at $Q$. Thus in homogeneous
coordinates
$$
 P=(s,-1,s+a),\qquad Q=(-s,1,1+bs),\qquad s>0 .
$$
Substitution on $CU,DU'$ gives
$$ ac+su=1,\qquad bd+v/s=1,\qquad uv<1 . \tag{1} $$

At $A,B$ opposite rays place $V_1,V_3$ on $AB$, and at $W,Z$
they place them on $FW,FZ$. Also $V_2=WA\cap BZ$. Put
$\alpha=a(1+1/b)$ and $\beta=b(1+1/a)$. We obtain
$$
 V_1=(1+\alpha,0),\qquad V_3=(0,1+\beta),\qquad
 V_2=(1+a,1+b,1-ab).
$$
The last expression is homogeneous. The consecutive neighbors
$U,W,A,T_A$ at $V_1$ put $T_A$ on $UV_1$. The reflected incidence
at $V_3$ gives
$$
 T_A=(1+\alpha(1+1/u),1),\qquad
 T_B=(1,1+\beta(1+1/v)).
$$
The order at $V_2$ makes $T_A,V_2,T_B$ collinear. Substitution
in the intercept equation relative to $X$ gives
$$ ab+\frac{bu}{1+u}+\frac{av}{1+v}=1 . \tag{2} $$

### The next two sectors

At the regular $L$ the neighbors $M,T_A,V_2,L'$ are consecutive,
and likewise at $L'$ by reflection. Thus $M,L,L',M'$ are
collinear. By opposite rays at $T_A,T_B$, the point $M$ is next
past $T_A$ from $A$ on the horizontal through $X$, and $M'$ is
next past $T_B$ from $B$ on the vertical. Neither can pass the
point at infinity on its support because of $FW,FZ$. Their
common line misses $X$ and has homogeneous equation
$$ \lambda(x-z)+\mu(y-z)=z,\qquad \lambda,\mu\ge0 . $$
A zero coefficient allows the corresponding intercept at infinity.

By the opposite rays at $T_A,V_2$, the point $L=(x,y,z)$ lies
on $UV_1$ and $BZ$. Substituting $y=z+bx$ gives
$$
 (\lambda+b\mu)x=(1+\lambda)z,\qquad
 (u-b\alpha)x=(\alpha+u(1+\alpha))z .
$$
Here $x=0$ would force $z=y=0$. The first equality gives
$z/x\ge0$, hence $u\ge b\alpha=a(1+b)$. Reflecting gives
$v\ge a\beta=b(1+a)$. Write $t=ab<1$ by (2).
The left side of (2) is now at most
$$
 t+\frac{(v-t)u}{1+u}+\frac{(u-t)v}{1+v}
 =1-\frac{(1-uv)(1+u+v-t)}{(1+u)(1+v)}<1
$$
by (1). This proves the incompatibility.


### The +xext entry

At X with four R neighbors and one failure, look at the three
remaining triangles in the order $XWA,XAB,XBZ$. Claim once when
the middle exterior apex is G and the two outer exterior apices
exist and have multiplicity at least three. In the refined e codes the middle
is R0 and each outer one is R0 or R2, never RJ. We give offers
for this claim on a quadrilateral with no high corner.

* At an ordinary center offer once per failure between two R
  neighbors when some neighbor is not R, there is more than one
  failure, or the middle exterior face is nontriangular. This
  covers the case of an ordinary $F$ by the
  [opposite ordinary corners test](polyfan_close.md#a-quadrilateral-with-two-opposite-ordinary-corners).
  In applying that test, its two traced supports must be distinct
  and the four-edge cycle is impossible even with sixteen vertices.
* At an R center $F$, for each failure between R neighbors $W,Z$,
  read the order $W,Z,Q,D,C,P$. Offer once if $P$ or $Q$ is
  nonregular or any of the four sectors $ZQ,QD,CP,PW$ fails.
* At an R center $W$ with an ordinary neighbor $X$ flanked by one
  failure and one triangle, use the order $X,A,V_1,U,P,F$,
  failure at $FX$. When $F$ is R, $P$ regular and $PF$ triangular,
  offer once if $A$ is not R, $V_1$ is nonregular or any of
  $AV_1,V_1U,UP$ fails. Use the same rule at $Z$.
* At an R center $A$ with an ordinary neighbor $X$ flanked by
  triangles to R neighbors $W,B$, use the order $X,B,V_2,T_A,V_1,W$.
  Test the orientations with $V_2$ G and sector $V_1W$ triangular.
  Require the far bit for $AB$ to be 0. When $V_1$ is G require
  the far bit for $AW$ to be 1 as well. Indeed the bit through $B$
  records the triangle $XBZ$, and the bit through $W$ records
  the failed sector $WXZ$. Both are read at $A$ from the same
  choices used in the a and e entries. No far bit is needed for
  $AW$ if $V_1$ is not G.
  Offer once per such ray to $X$ if in at least one tested
  orientation $V_1$ is nonregular, $T_AV_1$ fails, or the
  following condition is false. Either $T_A$ is G, or $T_A$ is R
  and $V_2$ has mark 3 or 5 at $A$. Use the same rule at $B$.

To check sufficiency assume there are no offers. In particular
$F$ must be R. Its four triangles give the premise of the
boundary test at $W,Z$, and their triangles give the premise at
$A,B$. In the last test a G vertex $T_A$ has all sectors
triangular. For $T_A$ of type R, the
[G pair list](fan-stars.md#flags-and-g-sectors) gives mark 1 or 5
at the other end of $AT_A$ for the apex $V_2$. Both require
a G neighbor $L$ immediately past $V_2$ at $T_A$. Thus $LT_AM$
is triangular in either case. Reflection gives $L'T_BM'$.
All three conditions of the incompatibility now hold.

At $F$ the failed sector determines the opposite claimant.
At a boundary or interior neighbor the indicated ordinary ray
determines it. These two uses are disjoint since the ray has one
or zero adjacent failures respectively. The rule at an ordinary
center is again indexed by the failed sector. Thus every offer
is used at most once.

## Euler allowance

Let $q$ count all failed corners at R and X, and put
$b_H=\sum_{r\ge4}(r-3)t_r$. The difference
$$
 4(t_2-3-b_H)-q
 =\sum_{\text{faces of length }d\ge4}\big(3(d-4)+h_d\big)
$$
has $h_d$ equal to the number of high corners of that face. Use
this allowance only for claims of **+opp**, **+arctic** and
**+xext** omitted from matching in the following cases.

The three claims are disjoint at a single failed corner. They
require respectively an R center with both bounding rays to X,
an R center with one ray to X and the other to R, and an
ordinary center with both rays to R. For each of their prices
$B$ the integer check includes $0\le5B\le3E_{12}$.

* For $d\ge5$ omit all three kinds of claims from the offer
  matching. There are at most $d$ such claims, of total price
  at most $3E_{12}d/5\le3E_{12}(d-4)$.
* On a quadrilateral with a high corner, a corner adjacent to
  a high corner has none of the three claims. Thus at most one
  nonhigh corner can cost anything, and the price of its claim
  is at most $E_{12}$.

On every quadrilateral without high corners all three kinds of
claims have already been matched separately. The offer counts
for any one price never require an offer twice. Different prices
have their own entries also when the same star supplies more
than one of them.

## Numeric checks

The [price table](polyfan_peak.csv) stores $4p=48$ with denominator
176. The boundary and high-line calculation is the one in
[the preceding table](polyfan_curve.md#prices-and-scope). In
particular for $4\le r\le13$, $V_r=\lfloor r(89-r)/2\rfloor$
and $8\le v\le V_r$ use the
[chain bound](polyfan_close.md#the-resulting-prices) and verify
$$
 V_r\max(0,6v-12j_0(v,r)+66)
 \ \le\ v\left((X_{12}+4E_{12})\binom r2+
 4E_{12}(r-3)-2r A_{12}\right).
$$
The minimum margin after division by $v$ is $1602/11$ at
$(r,v)=(5,9)$. With the Euler payment above this gives the
stated integral-piece demand.

Run the two price checks and the coordinate calculation from the
repository root.

```text
python -B triples/polyfan_peak.py
python -B triples/polyfan_peak_audit.py
python -B triples/polyfan_peak_coordinates.py
```

The [first check](polyfan_peak.py) builds on the previous star
generator and uses 6,845 local integer comparisons. The
[independent check](polyfan_peak_audit.py) takes only the CSV
as input and uses 66,405 local comparisons with 156 RR end
types. Both use 3,310 high-line comparisons with different
minimizations. The [coordinate calculation](polyfan_peak_coordinates.py)
expands the homogeneous identities and final factorization over
the integers. The optional proposal stage is separate. These
arithmetic tests assume the geometric arguments and the matching
of claims to offers above.
