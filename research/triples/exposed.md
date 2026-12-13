# Exposed blocks and a shared missing apex

These geometric payment rules apply at sizes 231 through 233.
The [rate comparisons](check_exposed.py) and the independent
[slot calculation](audit_exposed.py) check the arithmetic. The
incidences that justify the rules remain part of the real reduction.

## Notation and prices

Keep the [two-edge credits](short-payments.md) for isolated G
letters, all the primary discounts, and the two opposite systems
of [cuts](six.md). Work in half units on the mean. Keep
$H,q,s,r,z,R_0,\Delta,R,G,T,U,K,\tau$ as at 234 and put $h=G-T$.
Here $H=2+p/2$ with $18\le p\le27$ in the first account and
$H=9/2$ in the second. Use the following prices.

| Account | $\beta$ | single apex $c$ | $d$ | $P$ | $L$ | $m_0$ |
|---|---:|---:|---:|---:|---:|---:|
| Six directions | $r+9$ | $r/2+3$ | $0$ | $3$ | $3$ | $3/2$ |
| Nine-unit cover | $7/2$ | $9/4$ | $1/2$ | $0$ | $1/2$ | $0$ |

An isolated G with $j$ arrivals pays $j(r/2-\tau)$, plus $P$ if a
reservation is needed. Write $I=P+r/2-\tau$ for the one-arrival
bound and $a=q-r/2$ for the saving by a pair accepting its only
arrival. In particular $I=r/2$ or $3/16$. Two isolated G with an
exceptional neighbor require [at most one reservation](threshold-261.md#two-separated-g-neighbors).
The prices at a full corner and at a special request are now related
by
$$
 B=R-G+\beta/2,\quad D=(3(R-G)+\beta)/4,\quad F=1+4G-3R-\beta,
$$
$$
 Q_0=1-R+G+T/2-\beta-F,\qquad \eta=\beta/2-h .
$$
Use the [ordinary-center rules](threshold-246.md#prices), with
$B,Q_0$ on special and nonspecial boundary requests. A double
apex request costs $2D-c$ per request. The two adjacent failed
sides at a no-failure ordinary center still collect at least
$4D$. A single boundary request at a regular corner of one failure
has debt at most $\beta/2$ for three G, $\eta$ for two and zero
otherwise. Here $0\le\eta\le h$.

## Transferred edges and multiple failures

An ordinary center with one failure, no high neighbor and an
ordinary neighbor takes $\beta$ from one adjacent ordinary vertex
with several failures. The [ordinary edge lemma](../../docs/descent/ordinary-gaps-858.md#two-local-reserves)
gives such a vertex. Each edge used this way borders a triangle
and a failure, since a receiving endpoint has exactly one failure.
At the paying vertex a triangular sector can contain **at most one**
such edge. If both edges were used, the triangle would have three
ordinary vertices. The two edges at either receiving vertex would
each require a failed sector on the side away from the triangle.
These are distinct sectors of its four-ray star.

Thus at $f\ge2$ failures there are at most two transfers. With an
untouched regular neighbor and any transfer, that neighbor is shared
with another exceptional vertex, as at 246. Allowing $d$ per sector
for the [three-ordinary rule](ends.md#fitting-the-requests), use
$$1-fR+\max(G,T/2+2\beta,2\beta)+fd\le F.$$
On a quadrilateral $XWYZ$ with $X$ special and $Y$ exceptional,
both regular ends have at most two G. After the two-boundary rule
allow $2\eta$ at $Y$. If $Y$ is ordinary with $f\ge2$ and has
an untouched regular neighbor, the two rays to $W,Z$ already
give three regular neighbors in total, leaving at most one transfer.
Even adding the supplement at all failures we have
$$1-fR+\max(G,T/2+\beta,2\beta)+f(d+2\eta)\le F.$$
At one failure or at a high vertex use the
[exceptional opposite rule](short-payments.md#exceptional-opposite-vertex).
In particular an unused high allowance belongs to the first regular
ray on that face in cyclic order. Keep $A_0=1+G+T-F$ and
$B_1=1-R+2G-F$ and the nonconsecutiveness bound for expensive rays.

Use the [six-ray masks](check_exposed.py) at a regular vertex with
several failures. As at 234 the triangular side of a special
request cannot have an exceptional neighbor next to its requester.
Keep the three units for a failed join at opposite failures
without exceptional neighbors in the first account. Use the
following reserves at a failed sector.

* With two regular sides and $i$ actual apex requests there,
  the extra required after paying these is at most
  $\max((3-i)\Delta,(2-i)\beta/2)$. On a regular quadrilateral,
  each request also goes to the other endpoint of its edge,
  precluding a full corner there. With an opposite special center
  the only debts are along unused sides. These two cases are
  disjoint. The test charges at least $\beta/2$ on each unused
  side and adds $\max(3\Delta-\beta,2\Delta-\beta/2,\Delta)$.
* With just one regular side, the opposite vertex can be full
  only if the regular side has no apex request. Thus take the
  larger of the actual apex rate and $\beta/2+\Delta$ on that
  side, in addition to the boundary side. The other regular corner
  shares that apex request whenever it is made.
* With no regular side keep the actual boundary rates or
  $\beta/2$ on unused sides.

There are 3,648 pairs of failure and exception masks in each
evaluation. All the tests bound affine costs by affine allowances,
taking maxima over the choices, so checking both endpoints suffices.
For long faces and two boundary requests at one corner keep the
[face payments](ends.md#fitting-the-requests), with
$2B+T-R\le\min(G,3R/5)$, $2Q_0+T-R\le d$ and $\Delta\le3R/5$.

## Mixed requests

On the special quadrilateral $XWYZ$ keep the triangles $XWA,XAB,XBZ$.
Use **type A** at $W$ or $Z$ for a single failure with the special
request and three G. This designation is separate from the name
of the vertex $A$. A mixed request at $W$ uses an ordinary apex
$P'$ across $WY$. The order there is $X,Y,P',R',v,A$, with
$R'$ the next neighbor of $P'$ and at most $v$ G. With no G use
$3+B+c\le R$. If $A$ is full it proposes toward $v$ at $W$.
In the six-direction account a possible second arrival only lowers
the cost, so $3+(H-2)/2+I+B+c\le R$. In the cover $U+B+c\le R$.
Otherwise $A$ saves $h$ from its allowance at $X$, so
$U+B+c-h\le R$. A second mixed end uses the other interior neighbor.
With a nonspecial request $U+Q_0+c\le R$.

If $Y$ has one failure and this apex request, it can also face
a single debtor $Z$. Use $T+c+\eta\le R$ unless $Z$ is of type A.
In that case $Z$ proposes. At $Y$ the four consecutive letters
$Z,W,P',R'$ are D. Thus any two G are
a pair and accept, saving at least $q-r=s$ even with a second
arrival. Use $\max(T-s,U)+c+\beta/2\le R$. At several failures the
unused side suffices.

## A full opposite corner and the two possible transfers

Suppose $Y$ has four G. A multiple failure at either end already
pays for $\Delta$ and the other end. A failure at $A$ or $B$ saves
a full $G$. Otherwise use the [exterior cycle](ring-payments.md#one-transfer-through-a-split-vertex).
The blocks at $W,A,B,Z$ each have three exterior slots, sharing the
flank between neighbors. The two outermost flanks are G by $Y$.
We need to save $\beta+\Delta$ relative to charging $G$ at all four
blocks. The [pentagon obstruction](pentagon.md) excludes four full
blocks. A block with at most one G forces another deficiency since
full neighbors on both sides force two G. Two such blocks save
$2(G-U)$. With at least two more deficiencies use $G-U+2h$.
If there is only one other deficient block and it has two G, the
two deficiencies share a missing flank. The pair at the latter
block accepts from its full neighbor and saves at least $s$ even
with another arrival. Then $G-U+h+s$ suffices.

Now all deficient blocks have two G. Each saves $h$. At the end
of an interval of deficiencies next to a full neighbor, counting
$Y$ as full, refine this as follows.

* With a missing shared flank the other block on this flank also
  has two G. The missing apex cannot propose. Its consecutive rays
  include the two G middles separated by the two block vertices.
  For a proposal both remaining letters would be G, making all
  neighbors regular and all sectors triangular, a contradiction.
  Thus a pair next to a full neighbor accepts just once, saving $a$.
* With a missing middle the two isolated G have at least one D
  flank beyond them at that middle. By the
  [one-reservation argument](threshold-261.md#two-separated-g-neighbors)
  at least one costs no reservation. With exactly one full neighbor
  they cost at most $\max(I,P+r/2-\tau)=I$ together. With two full
  neighbors use $I_2=I+r/2-\tau$. Two adjacent missing middles
  give four consecutive D at the common G, which costs zero at
  either block since neither block proposes.

Put $u=\min(a,q-I,q-I_2)$. Four deficiencies save at least $4h+u$
and three save at least $3h+2u$, using distinct exposed blocks.
Two nonadjacent ones save $2(h+q-I_2)$. Two adjacent ones with
missing middles save $2(h+q-I)+2s$, using a free end toward a full
neighbor or the common G with six D neighbors as in the
[adjacent-block argument](ring-payments.md#a-full-corner-opposite-the-special-center).
Each reaches the target.

### A missing shared flank

For just two adjacent deficiencies with the missing shared flank,
use $2(h+a)+m_0\ge\beta+\Delta$. To fund $m_0$, look at the shared
missing apex $V$ itself. Its order is
$$ T_i,C_i,C_{i+1},T_{i+1},Q',P' $$
where the $C$ are the two block vertices and the $T$ their G
middles. All neighbors are regular. The G middles supply four
triangular sectors, and the sector between the two block vertices
is triangular by the exterior construction. Since $V$ is D, the
sector between $Q',P'$ fails. Both are D. Thus $V$ has one failure,
no exceptional neighbor and exactly two **opposite** isolated G.
Its only triangular sector between two D rays identifies the two
block vertices. Across their edge the unique other triangle has
apex $X$. This specifies the only claim on $V$. Allow $K+m_0$
there before settling its own face. No request or failed-join
payment occurs at $V$.

### A missing middle

One deficient block means a missing middle $t$ with a full
neighbor on each side. A D flank beyond an isolated G gives a
[free singleton end](threshold-252.md#unused-singleton-ends) worth
$2s$ at the full neighbor. With two D flanks both reservations drop
out and $h+4s+q-2(r/2-\tau)$ suffices. With just one D flank use
$$ h+2s+q-I_2+L\ge\beta+\Delta . $$
As in the [split transfer](ring-payments.md#one-transfer-through-a-split-vertex),
$t$ has order $v,w,v',g,b,e$, with G letters $v,v',g$, one failed
sector $be$ and no exceptional neighbor. Its isolated D ray $w$
identifies this transfer uniquely. At $t$ the isolated G $v$
needs no reservation.

Write $E=3+3(H-2)/2+z+q$ for the base including the unproposed
pair in a split. Allow including this transfer
$$ C_0=E+\max(P,L),\qquad C_1=E+\max(I,L+r/2-\tau) $$
according as $e$ does not propose or proposes. Subtract $a$ if
$b$ proposes, since that arrival is accepted. The only other
D neighbor is isolated. A split cannot also be the missing shared
apex, which has just two G.

## Regular quadrilaterals

Apply the [four-corner obstruction](ring.md). With a multiple
failure the reserves already cover the possible full corners.
With all failures single measure savings relative to $R_0$.

* At most two G save $4\Delta$ by
  $\max(K+m_0,T+c,3+2c)\le R_0-4\Delta$.
* Three consecutive G save $2\Delta$ by $G+c\le R_0-2\Delta$,
  and the missing flank gives another nonfull corner.
* A split saves at least $\Delta$. A full neighbor proposes, so
  $\max(C_1,C_0-a)\le R_0-2\Delta$ applies with one full neighbor,
  and $C_1-a\le R_0-4\Delta$ with two.

Thus one nonfull corner suffices if alone. Otherwise either all
fit $R$ or two different nonfull corners border full corners.
With just one exceptional corner making no special request and
the opposite corner full, keep $2(R-G-Q_0)\ge\Delta$ as at 237.

## A nonfull opposite corner

Return to $XWYZ$ with $X$ special and $Y$ regular. Multiple
failures and apex requests at $Y$ have been handled. With one
failure and no request the cost for at most two G there includes
any transfer from a shared missing flank.

* With neither end of type A use $K+m_0+2\eta\le R$. An end with
  multiple failures supplies the unused side toward any debtor,
  and an end with at most one G gives $K+m_0+\beta-G+U\le R$.
* In the cover $K+\beta\le R$ already suffices. In the first
  account an isolated G with an arrival costs at most $I$ even
  with two arrivals. Two A ends force opposite isolated G with
  an arrival each. The [relaxed obstruction](threshold-246.md#the-two-middle-letters-at-the-opposite-corner)
  saves $h$ in the interior, giving
  $H+1+z+2I+m_0+\beta-h\le R$.
* With just one A end and another two-G end, use
  $\max(T,H+1+z+I+P)+\beta/2+\eta\le R$ if no transfer is
  needed. For a transfer there are two opposite G, so both
  flanks are G. If the interior neighbor of the two-G end is full,
  that end has a missing middle and just one proposal from the
  interior. This saves $q-I$. Otherwise the interior saves $h$.
  Use $H+1+z+I+P+m_0+\beta/2+\eta-\min(h,q-I)\le R$.

With three consecutive G keep the
[missing-flank argument](short-payments.md#fewer-g-letters-at-the-opposite-vertex).
The deficient end faces either a deficient interior neighbor or a
full one whose proposal is the only one at the pair. Thus
$G+\beta/2+\eta-\min(h,a)\le R$, and $U+\beta\le R$ for an end
with at most one G.

### A split at Y

Use $e,b$ on the isolated and paired sides. Both flanks are G.
A multiple failure at either end releases its unused side. With
at most one G at either end use
$$ \max(C_1+\beta,C_0+\beta-a,C_0+\beta-h)-G+U\le R . $$
Otherwise each end has at least two G and proposes exactly when
it is type A. The four amounts, in order both, only $e$, only $b$,
neither, are
$$ C_1+\beta-a,\quad C_1+\beta-h,\quad
   C_0+\beta-h-a,\quad C_0+2\eta . $$

Two interior deficiencies save $2h$. At most one G at an interior
block saves $G-U$. For just one two-G interior deficiency use one
of these savings.

* With full neighbors on both sides a missing middle gives
  $h+2s$ by the free end.
* Next to a deficient end a shared missing flank gives $h+a$ at
  the interior block. With adjacent missing middles the common G
  costs zero at both. The other two letters cost at most $I+P$
  in total, since $Y$ does not propose. This gives $h+2q-I-P$
  beyond the initial saving already used at the deficient end.

Each amount suffices even for the largest of the four charges.
If both interior vertices are full, both ends cannot be A by the
relaxed obstruction. If $b$ is deficient its missing middle gives
$q-I$, and $2s$ at the full neighbor or on the unproposed pair
at $Y$ by the [free-end argument](threshold-246.md#the-two-middle-letters-at-the-opposite-corner).
If only $e$ is deficient the cover already fits. In the first
account use $q-I$ there and $2s$ at the full interior neighbor,
or save $P$ at the unproposed isolated letter of $Y$. In this last
case there are four D rays and $Y$ cannot be linked through a
missing middle by the [ray order](ring-payments.md#the-isolated-side-does-not-propose).

All singleton ends here are first uses from the
[disjointness proof](ring-payments.md#disjointness-and-prices).
Both types of transfer are included before settling the failed
face of the paying vertex. Neither consumes a second singleton end
at that vertex.

## Total

The [rich-line deductions](six.md#regular-and-exceptional-costs)
use $A_0,B_1$ above. In the cover $\alpha=8R+2F=177/2$ and
$4\alpha+24R=648$. The deductions at four and five are
$354,2929/4$ respectively. The resulting price retains
$354t_4+73X$. In particular $4\cdot54\le354$ and
$160\cdot54\le73\cdot136$ for the [residual bounds](threshold-258.md).
In the first account $\alpha=19H-24$ and $4\alpha+24R=142H-210$.
The rich-line allowance through 233 is at most 175, with margin
at least 38. The resulting bounds, with $\delta=2[3\mid n]$, are
$\overline{J_9}\le177(n-\delta)/2-648-354t_4-73X,$
$H_p=n^2-15n+74-(19n/2-71)p+(14+19p/2)\delta.$
