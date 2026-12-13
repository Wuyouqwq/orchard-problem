# Paying for a forced double on a quadrilateral

Use [the determinant and order argument](forced-edge.md) in
addition to the [payments at 216](relays.md). In particular,
keep the duplicate saving on two transverse singletons, the
enhanced cover rejections at one missing interior middle, and
the rule for sharing a bill at an untouched neighbor of ordinary
vertices. Charges below apply in half units on the mean.

## New prices

Keep $G,T,U,K,R_0,h,q,r,s,\tau,P,I,L,m_0,a_0,C_0,C_1$ from
[219](flank-prices.md) and $\epsilon$ from 216. Write
$$
 R=R_0-\Delta,\quad t=\beta+\epsilon,\quad F=1+4G-3R-t,
 \quad B=R-G+\beta/2,\quad \eta=\beta/2-h.
$$
Use $c_2=(2R-3)/4$ and $c=(3(R-G)+t)/2-c_2$ for a double
and a single request respectively. Put $d=0$ and
$Q_0=1-R+G+T/2-t-F+[{\rm six}]/4$.

| Account | $\Delta$ | $\beta$ | $\epsilon$ | Fee |
|---|---:|---:|---:|---:|
| Cover | $11/8$ | $39/8$ | $3/4$ | $1/16$ |
| Six directions | $2$ | $r+9$ | $3$ | $0$ |

For example the cover uses $R=91/8$, $F=-17/4$, $B=83/16$,
$Q_0=3/4$, $c=2$ and $c_2=79/16$. Check ordinary and high
centers, the opposite sectors and the mixed fees exactly as
at 216. At a regular vertex with several failures and a sector
with two regular sides, bound a side's possible apex rate and
$\beta/2$ by their maximum $b_i$. Use
$$
 \max(b_1+b_2,\max(b_1,b_2)+2\Delta,3\Delta).
$$
For a regular quadrilateral an actual request precludes a full
corner at the other endpoint. With two such requests the half
reserves at the two neighbors still cover the last possible full
corner. With a special center opposite use the unused sides.
The [other reserves](exposed.md#transferred-edges-and-multiple-failures)
apply without change, including the [releases on two special
requests](opposite.md#prices-and-faces) in the cover.

## Regular quadrilaterals

It remains to deal with corners having just one failure each.
There are no apex requests, by the [adjacent failures at the
apex](relays.md#full-corner-reserves-and-the-seven-slots). Use
four labels at each corner.

* A full corner costs $R_0$. Save $\epsilon$ on each edge
  between full corners.
* A corner with at most two G or three consecutive G costs at
  most $\max(K+m_0,G)$, including a possible link.
* A split with its pair facing right or left costs $C_1$ if
  the neighbor on the isolated side is full and $C_0$ otherwise.
  Subtract $a_0+\epsilon$ if the neighbor on the pair side is
  full. The first term uses acceptance and the second the double
  flag. With two splits facing one another on their pair sides
  take $\epsilon$ just once. Neither pair has an offer, by the
  [isolated D rule](forced-edge.md#proposals-and-disjointness).

The [first ring obstruction](ring.md) excludes four full
corners. The other $4^4-1$ bills are at most $4R$.

## A special center

Keep $XWYZ$ with $X$ the special center and consecutive blocks
$W,A,B,Z$. Use the old $\epsilon$ at $AB$ or an interior
deficiency whenever the [219 argument](flank-prices.md#the-extra-cost-of-a-special-center)
calls for it. This also deals with the mixed request at $W$
using the [fee rule](relays.md#how-the-cover-pays-the-fees).
The following are the changes at $Y$.

**Apex request.** Suppose $Y$ has just one failure, receives a
single request across $WY$ and faces a debtor at $Z$. If $Z$
has three G and $Y$ has two, these two are consecutive. The
four D letters are $Z,W,P',R'$ where $P'$ is the ordinary apex
and $R'$ its other neighbor. Give priority to $Z$ as specified
in the [edge lemma](forced-edge.md#proposals-and-disjointness).
Thus $Y$ saves at least $s$ even with a second arrival, and
$YZ$ saves $\epsilon$. The three bounds for a deficient $Z$,
a pair and at most one G at $Y$ are
$$
 \max(T+c+\eta,T-s+c+\beta/2-\epsilon,U+c+\beta/2)\le R.
$$

**Missing outer flank.** Suppose $Y$ has no request and the
flank on $WY$ is missing. With at most two G at $Y$ there is
no link. If neither end is full or $W$ has at most one G use
$\max(K+2\eta,K+\beta-G+U)\le R$. Otherwise $Z$ is full, $W$
has a pair and a full $A$ sends, saving at least $s$ even with
another arrival. With $A$ deficient take $h$ there. Use
$$
 \max(T,H+1+z+I+P)+\beta/2+\eta-\min(h,s)\le R
$$
where $z$ is one in the cover and zero otherwise. If the
deficiency of $A$ was used, take the separate $\epsilon$ for
$X$ from the deficiency of $B$ or the forced double at $BZ$.

With three consecutive G at $Y$, use $U+\beta\le R$ when $W$
has at most one G. Otherwise use the [one-sided acceptance](short-payments.md#fewer-g-letters-at-the-opposite-vertex)
at $W$ or the deficiency of $A$. A full $Z$ now gives the
additional $\epsilon$ on $YZ$. At a deficient $Z$ use $h$.
Thus
$$
 G+\beta/2+\eta-\min(h,a_0)-\min(h,\epsilon)\le R .
$$
For the separate credit at $X$ take $AB$ if full, a still
unused interior deficiency, or $BZ$ if full. The only
remaining case has a deficient $A$, full $B$ and deficient $Z$.
Both flanks of $Z$ are G. A missing middle receives a proposal
from $B$ and at most one from $Y$.
With one arrival it saves $q-I$ beyond $h$. With two it saves
$q-I-(r/2-\tau)$, again at least $\epsilon$.

**Both outer flanks G.** Use the [seven slots](flank-prices.md#both-outer-flanks-are-g)
and all the [216 savings](relays.md#full-corner-reserves-and-the-seven-slots)
for four G, a split or opposite isolated G at $Y$.
The exclusion of seven ones is unchanged. Add these payments.

1. For four G at $Y$ take $\epsilon$ on $WY$ whenever $W$
   has its middle G, and likewise at $Z$. A pair there accepts
   from $Y$ by priority next to $X$.
2. For a split with its pair toward $Z$, take $\epsilon$ on
   $YZ$ if $Z$ is full. If just the middle of $Z$ is missing,
   take $s$ in the cover in addition to the previously counted
   block savings. In the six-direction calculation keep $2s$.
   Use the [free end beside the full block or the unproposed
   pair](threshold-246.md#the-two-middle-letters-at-the-opposite-corner).
   In the cover this end has $2s$ and we need only $s$. At the
   unproposed pair there is neither a primary nor a rejection.
   A proposal at the opposite end may use $s$ here by the
   [opposite rule](opposite.md#the-second-payment-at-a-d-flank),
   leaving the required $s$. A second use in the other direction
   would require this pair to propose.
3. With all middles G and the three shared flank bits $0,1,0$,
   take $\epsilon$ at $AB$. Both pairs are unproposed. Neither
   missing apex can send by the [shared-flank argument](exposed.md#a-full-opposite-corner-and-the-two-possible-transfers).
   Here the ordinary triangle version of the lemma applies.
   The same primary count for unproposed flags applies as at
   a quadrilateral.

Each new forced double is used on a specific edge. When two
sides share a G vertex, use the joint bound at that vertex.
The free ends at a missing middle require four consecutive
D rays, excluding their use for this double.

## Checks and totals

The [price check](check_edges.py) computes rational savings.
The [independent audit](audit_edges.py) sums costs in sixteenths,
using 47 ordinary choices, 18,775 simultaneous request choices in
3,648 masks, 381 slot cases and 255 regular bills at each price.
Only the numerical comparisons are automated. For six directions
check both endpoints, since each possible expense is affine in
$H$ or the maximum of affine expenses.

Put $Q=n-2[3\mid n]$. The cover gives $8R+2F=165/2$ and
$4(165/2)+24R=603$. At four and five the deductions are
$312,1319/2$ respectively. Thus
$$
 \overline J_9\le165Q/2-603-312t_4-65X,\qquad
 4\cdot54\le312,\qquad160\cdot54\le65\cdot136.
$$
The six-direction prices give $19H-31$ and $142H-250$.
Through 215 the rich-line allowance is 157 with slack at
least 36.
