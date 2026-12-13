# Two edges after a rejected proposal

Use the two systems of [cuts](six.md) and the
[middle-flag convention](threshold-240.md). Keep the ordinary
notation of the [regular quadrilateral argument](ring-payments.md).
All amounts below are in the mean of the two systems, in half units,
except in the accounting for a cut, which explicitly uses the sum.
The numerical checks are in [check_short_rates.py](check_short_rates.py).
The local incidences are geometric hypotheses of the numerical theorem.

## A larger saving at an isolated G

If an incoming proposal at an isolated G letter is rejected, give
the recipient a credit
$$
 \tau=3\ \text{in the six-direction calculation},\qquad
 \tau=3/4\ \text{in the nine-unit cover}.
$$
This includes isolated letters needing **no** three-D reservation.
Use this credit in place of the old $3/2$ for the reservation.
All middle-double credits retain their values.

To see this, let the proposal be on $bv$ with apex $a$, rejected
by $w$ at its isolated G letter $v$. The next letter after $v$
away from $a$ at $w$ is D, say $t$. At $v$ the four rays
$b,a,w,t$ occur in order, so the next vertex past $v$ on $bv$
is $t$. This is the [pairing rule](../../docs/descent/one-sided-strips.md#pairing-flags)
even when the fourth letter is D. Beyond $b$, the next edge has
a G apex on the proposing side, by the third consecutive G at $a$.
Thus the single cannot have a coincident cut on that side at
either endpoint. There is no such credit on a wholly G line.

Work in the **sum**. The new credit costs six or $3/2$ respectively.
If active, the single cuts at $v$ or $b$. In the indicated direction
the next D is at most two edges away.

* If the skipped path ends at that D, it has at most one interior
  vertex, costing at most three out of $H-2\ge9$ for six directions.
  In the cover the entire path costs at most three out of $9/2$.
* If a cut intervenes, it is just one edge away. The cost is zero
  for the six-direction interiors and at most two in the cover.
  This leaves room for the new credit and the usual three or $1/2$
  from the other end. Two new claims facing each other would
  require a D just beyond each cut. The run would have only these
  two G letters, with no second flag on that side.
* A second credit on this same token can only come from a middle
  double pointing out the other end. The run then consists of just
  $b,v$. The original run price covers both G letters, even paying
  three each for six directions, leaving at least three in that
  account. In the cover $9/2$ covers the entire four-vertex path.
  The active token itself provides at least nine or $9/2$.
  For an inactive token the available $2r$ suffices for the new
  credit alone. In the two-credit case add the three spare at the
  run in the six-direction account. In the cover $2r\ge2$ suffices.
  The opposite side can have at most one flag here and the same
  run price is available in its own system. For an inactive single
  with a double at its own edge there would already be a conflict,
  so it cannot compete with an opposite flag.

In the last case the inner endpoint on the side of the middle
double is paid by the base price in the system of the proposal.
This is exactly the one-system payment in the
[middle-double proof](threshold-240.md#a-double-on-the-middle-edge).
Thus we never need to reuse the spare for a singly credited inactive
token. The other credits still use the
[short paths](six.md#short-paths-fund-the-credits). A skipped path
paying an [opposite middle cut](credit.md) has no D within even
three edges in the indicated direction. The primary discounts are
unchanged, with no parity bonuses.

## Local prices

Use $H=2+p/2$, $18\le p\le27$, or $H=9/2$ in the cover. Keep
$q,s,r=q-s,G,T$ and the full-corner cost $R_0$ from the
[previous prices](ring-payments.md#the-reserve). Write $z=0,1$
respectively and put
$$
 h=G-T,\quad R=R_0-\Delta,\quad \eta=\beta/2-h,\quad
 E=3+3(H-2)/2+z+q .
$$

| Account | $\Delta$ | $\beta$ | single apex $c$ | $d$ | $U$ | $K$ |
|---|---:|---:|---:|---:|---:|---:|
| Six | $3/2$ | $r+15/2$ | $r/2+9/4$ | $0$ | $3+(H-2)/2+r$ | $H+1+2r$ |
| Cover | $1/2$ | $3$ | $9/4$ | $1/2$ | $37/8$ | $T$ |

An isolated letter with $j$ arrivals costs $j(r/2-\tau)$ plus
three if the six-direction reservation is needed. Allow negative
entries, since we have already checked the simultaneous discounts.
Write $I=r/2$ or $3/16$ respectively for the upper bound with
**one** arrival. With none use $P=3,0$ respectively.
Thus $U$ pays for at most one G, $K$ for at most two without
exceptional neighbors. In the cover even opposite isolated letters
cost at most $3+(H-2)+1+4(r/2-\tau)\le T$ including their base.
In both calculations $T$ still suffices with an exceptional neighbor,
by the [one-reservation rule](threshold-261.md#two-separated-g-neighbors).

For a split of three G letters let $e$ be the neighbor beside the
isolated one and $b$ the neighbor beside the pair, as in the
[link calculation](ring-payments.md#one-transfer-through-a-split-vertex).
Only these neighbors can send proposals to the two blocks.
Allow $C_0=E+P$ if $e$ does not propose and $C_1=E+I$ if it does.
In either case subtract $q-r/2$ when $b$ proposes, by acceptance.
Include in these bounds the following possible link.

Suppose a special face has a full opposite corner and just one
deficient block, missing its middle $t$ between $v,v'$. Each
isolated letter receives a proposal from its full neighbor. With
two D flanks beyond $v,v'$ neither needs a reservation. Otherwise
use the unique D flank, say the one beside $v$. The
[free end](threshold-252.md#unused-singleton-ends) on this side
saves $2s$. The two letters together cost at most $r/2-\tau+I$.
To reach $\beta+\Delta$ we may add $L=3/2$ in the six-direction
account and zero in the cover:
$$ h+2s+q-(r/2-\tau+I)+L\ \ge\ \beta+\Delta . $$
The intervening vertex $t$ in the one-flank case is a split with
order $v,w,v',g,b,e$ as at 237. Its isolated D letter $w$ identifies
the unique link. At $t$ the G letter $v$ needs no reservation, by
the four D neighbors. We have $L\le P$ and $L+r/2-\tau\le I$,
so both split bounds include this link. The two-flank case needs
no link, by $h+2s+q-2(r/2-\tau)\ge\beta+\Delta$.

## Requests and multiple failures

Use
$$
 B=R-G+\beta/2,\quad D=(3(R-G)+\beta)/4,\quad
 F=1+4G-3R-\beta,\quad Q_0=1-R+G+T/2-\beta-F .
$$
A special and a nonspecial boundary request use $B,Q_0$ respectively.
An ordinary apex with two exterior failures at the recipient asks
$2D-c$ per request there. With $d\ge2Q_0+T-R$ the
[ordinary estimates](threshold-246.md#prices) pay the three-ordinary
case and all ordinary vertices from $F$. In particular for $f\ge2$
the cost is at most
$$1-fR+\max(G,T/2+2\beta,4\beta)+fd\le F.$$
Now $U+B+c\le R$ in both accounts. No mixed fee is needed.
The two-boundary and long-face payments are those of the
[original rules](ends.md#fitting-the-requests).

Use the six-ray test with two refinements. A boundary requester
adjacent on the triangular side to another exceptional ray is not
special, since those two vertices are adjacent. At a failed sector
with two regular neighbors reserve $3\Delta$ less $\Delta$ for
each actual apex request there. Indeed the regular vertex at the
other end of such a side has the same request and cannot be full.
It fits $R$ including that request, also in the mixed case. Hence
the remaining reserve covers any full corners on that face. With
just one regular neighbor reserve $\Delta$. Keep $\beta/2$ per
unused side, using the maximum of this and the adjusted rate for
a possible request. When no neighbor is exceptional, at most two G
letters use $K$ and a possible three are consecutive and use $G$.
At two opposite failures with no exceptional ray also retain three
for a [failed join](chains.md#when-two-paths-have-a-common-end).
The check covers all 3,648 masks at each endpoint. Each maximum of
affine choices is bounded by comparing all endpoint upper bounds.

For a regular quadrilateral use the [four-corner obstruction](ring.md).
If all failures are single, at most two G letters save $4\Delta$
relative to $R_0$, even with apex requests. Three consecutive G
save $2\Delta$ and force another nonfull corner. A split saves at
least $\Delta$, at least $2\Delta$ with one full neighbor, and
$4\Delta$ with both, since a full neighbor proposes on its side.
This gives at least $4\Delta$ in all cases as at 237.
With just one nonspecial exceptional corner and the opposite
corner full, the two adjoining corners leave
$2(R-G-Q_0)\ge\Delta$, or a multiple failure pays the drop.

## Opposite a special center

Use $XWYZ$, interior neighbors $A,B$ and **type A** for a full
three-letter end at $W$ or $Z$ as in the
[previous argument](ring-payments.md#one-transfer-through-a-split-vertex).
A single special request has debt at most $\beta/2$ at type A,
$\eta$ at two G letters and zero with at most one G.
Here are the details where a stronger estimate is needed.

### Exceptional opposite vertex

If $Y$ is exceptional, both ends have at most two G. Keep the
two-boundary rule when applicable. Otherwise we need at most $2\eta$.
A high $Y$ has an unused allowance for a regular neighbor on a
failed face, since that neighbor pays from its own sectors. Use
$2\eta\le G$ from the first such ray clockwise on each of these
faces, with distinct rays for distinct sectors. An ordinary $Y$
with one failure and no high neighbor is special itself, since
both ends are regular. With a high neighbor at most one untouched
regular neighbor remains, so the high-neighbor allowance $1-R+2G$
still fits after adding $2\eta$. An ordinary $Y$ with $f\ge2$ has
at most two ordinary neighbors, hence at most two transfers. Use
$$ 1-fR+\max(G,T/2+2\beta,2\beta)+f(d+2\eta)\le F $$
even paying this supplement on every sector. At high vertices the
original nonconsecutiveness bound on expensive rays is unchanged.

### Four G letters at the opposite vertex

A multiple failure at either end pays for the drop and the other
end by its unused side. Otherwise we must save $\beta+\Delta$
relative to charging $G$ for all four successive blocks $W,A,B,Z$.
A failure at $A$ or $B$ saves a whole $G$. We may therefore use
the [exterior slots](threshold-249.md#one-or-two-affected-blocks).
The [pentagon obstruction](pentagon.md) forces a deficiency. A block
with at most one G forces another deficiency and $G-U+h$ suffices.

Now each deficient block has two G, saving $h$. The following
refinements apply also to the two subcases used below.

* If two such blocks have a missing **shared** apex, that vertex
  cannot propose. As at [237](ring-payments.md#a-full-corner-opposite-the-special-center),
  its rays include the two G middles on the two sides of the two
  block vertices. To propose it would need all four remaining
  letters G. The sector between the block vertices is triangular,
  so all sectors would be triangular and all neighbors regular.
  Each pair next to a full neighbor therefore accepts the only
  possible proposal and saves another $q-r/2$.
* With a missing **middle**, at least one flank beyond the two
  isolated G letters is D. If one neighbor is full and the other
  deficient, the full-side letter receives one proposal. The other
  receives none. At least one needs no reservation. Their cost
  is at most $\max(I,P+r/2-\tau)=I$. With two missing middles at
  adjacent blocks, the common G costs zero at both, by four D
  neighbors and no arrivals there. With full neighbors on both
  sides the two letters together cost at most $I+r/2-\tau$.

Four deficiencies give $4h$. With three, take an outside deficient
block beside a full one, allowing $Y$ itself. A shared missing apex
or a missing middle gives at least $3h+\min(q-r/2,q-I)$. Two
adjacent deficiencies give $2(h+\min(q-r/2,q-I))$. Two nonadjacent
ones give $2(h+q-I-r/2+\tau)$. Each suffices. For one deficiency
use the link calculation above.

### Fewer G letters at the opposite vertex

Keep the unused sides in the multiple-failure case. With a single
failure and an apex request use $T+c+\beta/2\le R$. With at most
two G and no request, use $K+\beta/2+\eta\le R$. For two A ends
apply the [relaxed obstruction](threshold-246.md#the-two-middle-letters-at-the-opposite-corner)
to save $h$ in the interior and use $K+\beta-h\le R$.

With three consecutive G, a missing flank prevents type A at
its end. A multiple failure there releases $\beta/2$ by the unused
side. At most one G saves $G-U$ from type A. With two G the debt
on this side is at most $\eta$. An interior deficiency saves $h$.
Otherwise the two G form a pair accepting from the full interior
neighbor. Its other neighbor, the missing flank, cannot propose
by the same missing-shared-apex argument, since the middle at $Y$
next to this flank is G. Thus $G+\beta/2+\eta-\min(h,q-r/2)\le R$.

For a split, both flanks are G. No apex request is possible. Again a
multiple failure has an unused side. With at most one G at one
end we have $\max(C_0,C_1)+\beta-(G-U)\le R$. Otherwise both ends
have at least two G letters.

* If $e$ does not propose, the debt after possible acceptance is
  at most $N=\max(2\eta,\beta/2+\eta-q+r/2)$. Use
  $C_0+N-\min(h,2s)\le R$ with an interior deficiency or a free
  singleton end on the interior side of the missing middle at $e$.
  With the D flank toward the isolated letter this letter costs zero.
  In this case $Y$ cannot be linked, by the
  [ray order at the isolated letter](ring-payments.md#the-isolated-side-does-not-propose).
  Hence $E+N\le R$ suffices.
* If $e$ proposes, the cost is at most $C_1+\beta-q+r/2$ with two
  A ends and $C_1+\beta/2+\eta$ with just one. As before two
  interior deficiencies, a block with at most one G or a single
  missing middle between full neighbors suffice by $2h,G-U,h+2s$
  respectively. This includes the two-A case. For just $e$ of
  type A with one deficiency adjacent to $b$, use a shared missing
  apex or two missing middles. These save at least $h+q-r$
  or $h+2q-I-P$ in addition to the initial cost of $b$ as a
  two-letter block. In the latter case the letter toward the full
  neighbor receives a proposal and the letter toward $Y$ gets none.
* When both interior blocks are full, $b$ lacks its middle.
  Its two isolated letters cost at most $I$ together by the
  one-arrival calculation above. The other saving is $2s$ on
  the interior side or at the unproposed pair at $Y$ by the
  [free-end rule](threshold-246.md#the-two-middle-letters-at-the-opposite-corner).
  Thus $C_1+\beta/2+\eta-(q-I)-2s\le R$.

All free ends are the first ones used in the
[disjointness argument](ring-payments.md#disjointness-and-prices).
The link is already included before treating the linked vertex's
own failed face. No second free end or saving on an inactive
unproposed pair is needed.

## Resulting prices

The [rich-line calculation](six.md#regular-and-exceptional-costs)
now gives $\alpha=8R+2F=179/2$ and $4\alpha+24R=652$ for the
nine-unit cover. At four and five the deductions are $368$ and
$3009/4$. Thus, with $\delta=2[3\mid n]$ and $Q=n-\delta$,
$$ \overline{J_9}\le179Q/2-652-360t_4-75X. $$
For six directions $\alpha=19H-21$ and $4\alpha+24R=142H-198$.
Through $n=236$ the rich-line allowance is at most 178 and the
margin at least 68. The demand is
$$ n^2-18n+86-(19n/2-71)p+(17+19p/2)\delta. $$
In particular $H_{18}=n^2-189n+1364+188\delta$.
