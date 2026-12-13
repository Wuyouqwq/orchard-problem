# Charging the two opposite failed sectors together

Start with [the two systems at 219](flank-prices.md), including
the [priority rule](flanks.md) and the [opposite cuts](opposite.md).
All rates are in half units on the mean unless the sum is specified.
The [price comparisons](check_relays.py) use fractions. The
[independent audit](audit_relays.py) uses sixteenths and chooses
requests on all faces of a vertex simultaneously. The geometric
reasons for using the comparisons are given below.

## Two savings in the interior

**Six directions.** Increase the credit for a forced double at
an ordinary triangle to $\epsilon=3$. With just one double use
$2s\ge3$ from the two ends, as at 219. With two doubles the
common G vertex is the center of **two** transverse singletons.
Each skipped singleton has paid three for its only interior vertex,
covering all six directions. In each system keep just one of these
payments and release the other. For $j=1,2$ new claims the
[singleton accounting](flanks.md#how-much-is-free-at-the-shared-letter)
therefore gives
$$
 8s+3-(4-j)s-6\ \ge\ 3j .
$$
The six still pays for the two possible common designations.
Use the duplicate payment at this vertex only here.

**Cover.** Keep $\epsilon=3/4$. At a special center $X$ use
$XWYZ$ and the four successive blocks $W,A,B,Z$. Suppose $Y$
has four G, the only missing letter is the middle of $A$ or
$B$, and all four blocks have only their prescribed failures.
For the two rejected proposals to the deficient block increase
the credit from $3/4$ to **one** apiece. Both senders have three
G letters and cannot use a middle-double credit.

Work in the sum. For an active single use the
[half payment at a cut endpoint](flank-prices.md#one-g-and-a-cut-endpoint).
A path to D costs at most $3-1/2$, leaving two. An intervening
cut leaves at least $5/2$, enough with the older credit from the
other end. Two enhanced rejections cannot face one another.
For an inactive single the available $2r-2=7/4$ still covers
$4s$ for both possible uses of the [opposite transfer](opposite.md).
An unenhanced inactive single in that proof retains
$2r-3/2-1/2=7/4$. The two active singles there use different
paths on the opposite side. Thus no other credit needs to change.
The saving of $1/2$ in the mean is specific to the two interior
positions. At an end the neighbor $Y$ can have four G.

## Prices and ordinary centers

Keep $G,T,U,R_0,\Delta,R,h=G-T$ and the split and shared-flank
costs of 219. Use the following rates.

| Account | $\beta$ | $\epsilon$ | Single apex $c$ | Double apex $c_2$ | Fee $a$ |
|---|---:|---:|---:|---:|---:|
| Cover | $37/8$ | $3/4$ | $19/8$ | $83/16$ | $5/16$ |
| Six directions | $r+9$ | $3$ | $(3(R-G)+\beta+3)/2-c_2$ | $(2R-3)/4$ | $0$ |

In either case put
$$
 t=\beta+\epsilon,\qquad F=1+4G-3R-t,\qquad
 B=R-G+\beta/2,\quad\eta=\beta/2-h,\quad
 Q_0=1-R+G+T/2-t-F .
$$
Keep the earlier high allowances with this $F$. The
three-ordinary deficit is zero since $2Q_0+T\le R$.
At one failure keep $t$ for an ordinary transfer and $Q_0$ for
a nonspecial boundary. A special center needs $\epsilon$ beyond
its two special requests. At no failures use $1+G-2c-2c_2=F$.
This uses two adjacent exterior failures, as before.

At $f\ge2$ failures let $j$ count the transfers at this ordinary
vertex. Each uses a triangle, no two use the same triangle and
$j\le4-f$. A regular neighbor untouched by failures requires
two consecutive triangular sectors, so $f=2$ and there is at
most one such neighbor. Both transfers if present are beside
that neighbor. The latter then sees three consecutive exceptional
neighbors, forcing all but one of its rays D. It shares its bill
among at least three vertices. For $j=0,1,2$ use $G,T/2,U/3$
respectively for this untouched neighbor. Each transfer occupies
one of the failed sectors, distinct in this case. Such a sector
cannot also face a special center with two regular ends.
Without an untouched neighbor at least $\lceil j/2\rceil$
failed sectors are occupied. At each remaining sector allow
$2\eta$ as in the [exceptional opposite rule](short-payments.md#exceptional-opposite-vertex).
The cost including $1-fR+jt$ fits $F$. The independent test uses
all 47 choices of failed and transferred rays.

## A single apex request on a special face

Use the [mixed ordering](exposed.md#mixed-requests) at $W$,
with the ordinary apex $P'$ across $WY$. The order at $W$ is
$X,Y,P',R',v,A$, where only $v$ can be G. When the apex request
is single at $W$, the other edge from $W$ in the exterior cycle
of $P'$ is not failed. A vertex with just one failure always
receives an apex request as a single.

In the cover the possible shortfall $U+B+c-R$ equals the fee.
An apex request at $Y$ with a single debtor at $Z$ can also
need the fee. As at 219 the two bounds there are $T+c+\eta$
and $\max(T-s,U)+c+\beta/2$, both at most $R+a$. We call either
type of recipient weak on a special quadrilateral, even when
the actual bill fits. A nonspecial
boundary and an apex already fit $U+Q_0+c+a\le R$.

For six directions the second type needs nothing extra. For
the mixed request use $3+B+c\le R$ if there is no G. With $v$
G, a full $R'$ sends to $W$ and the one-arrival rate suffices.
Indeed $R'$ is the fourth neighbor of $P'$ when two adjacent
exterior sides fail and $W$ is a single recipient. The D neighbors
of $R'$ then include $W,P'$ and the other single recipient, so
three G there propose toward $v$. A second arrival only lowers
the cost. If the fourth neighbor has a failure or is deficient,
its saving from $G$ at $P'$ is at least $h$, enough for
$2(U+B+c-R)_+$. This pays for both possible single recipients.
With three or four exterior failures the receipts at $P'$ suffice
even after allowing $(U+B+c-R)_+$ for every single. This uses
no saving at $A$ or $B$.

## How the cover pays the fees

Return to the [paired request argument](threshold-246.md#a-single-boundary-request-and-a-single-apex-request).
With at least three exterior failures at the ordinary apex, take
the fee for every single recipient out of that apex's receipts.
With two adjacent exterior failures there is one common recipient
of the double requests. Its two failed sectors are opposite,
one beside each single recipient. Normally reserve the fee on
each double request at this common vertex to pay the associated
single's shortfall. Allow $c+a$ for a single request at a
regular vertex with multiple failures.

Use the following two exceptional cases in the mask calculation.

1. With exactly two opposite failed sectors and alternating
   exceptional and regular rays the two boundary requests can
   each be special. If they are, the regular ray between the two
   requesters on the triangular side is an interior neighbor of
   each. It costs at most $T/2$ to either, or zero if it has a
   failure. This leaves $G-T/2-\epsilon\ge3/4$ to each requester
   after its own new credit. Take $3/4$ from each for their common
   recipient. These payments use distinct interior rays if repeated
   at the other ends of a face. If either request is absent or
   nonspecial the rates already save at least $3/2$.
2. With four actual double requests at two opposite failures use
   $3+4c_2=2R$. If a request is absent, the other three together
   with their fees and the unused allowance fit. In the full case
   apply the pairing below. No regular side at this vertex is unused.

In the second case both apices on the triangular sides of each
failed sector are ordinary. A weak single recipient linked to one
of these double requests can only be mixed. The second type above
would put a boundary request at the common vertex. For one ordinary
apex with two adjacent exterior failures pair its two single
recipients. One strong recipient can fund a weak mate. At several
failures the strong recipient already allowed the fee. On a long
face use the surplus. With just one failure and no special boundary
use $G+c+a$ or $3+2(c+a)$, leaving at least $\Delta/2$ for a
regular quadrilateral. On this quadrilateral the two neighbors of
the common recipient each receive an apex request. If both have
one failure these two half reserves cover the only possible full
corner. A neighbor with several failures has the unused-side
allowance toward any full corner. On a special quadrilateral the
two ends both have the special request and the apex request, so
neither has a separate single-boundary debt.

If both mates are weak, the two opposite faces must be special
quadrilaterals. The [five consecutive vertices](threshold-246.md#a-single-boundary-request-and-a-single-apex-request)
on each of the two supports then force two lost interior
allowances on one face. Even reserving $\epsilon$ at each
center leaves $2G-2\epsilon\ge4a$, enough for both apices.
This argument is only used when both apices are at the same
common recipient. A weak single is linked to exactly one
double at exactly one ordinary apex. A recipient with two
singles allows both fees.

## Full-corner reserves and the seven slots

For an unused side and for two boundary requests keep the
[reserves at 219](flank-prices.md#prices). For a regular sector
with two apex requests there is no need to add $\Delta$ in either
account. Indeed the adjacent corners receive the same requests
and the two half reserves above apply. The very same argument
works at multiple failures if the other neighbor of a possible
full corner has another failed sector as well. On a regular
quadrilateral with only single failures there are **no** apex
requests. Every failed exterior side of an ordinary apex is
adjacent to another failed exterior side, so at least one
recipient would have multiple failures. Thus use the same split,
two-letter and three-consecutive-letter comparisons with no
apex rate on such a face.

Use the [seven slots](flank-prices.md#both-outer-flanks-are-g)
with the new prices. Charge a transfer for **each** missing
shared flank separating two pairs. The [uniqueness at the missing
apex](exposed.md#a-missing-shared-flank) uses its only triangle
between two D rays, so different such flanks use different
transfers. The other shared-flank savings and the split rule
remain as at 219. With one missing middle at an interior block
and four G opposite, use the enhanced rejections proved above.

Suppose there are two missing middles in otherwise full blocks
and four G opposite. In the six-direction calculation save
$2s+\min(2s,3)$ instead of $2s$.

* If separated, each block has two full neighbors and provides
  a free end of its own.
* If adjacent, the common G costs no reservation at either block.
  If a D flank faces a full neighbor there is a free end and the
  other G at that deficient block also needs no reservation.
  This removes three. Otherwise the [common G has six D rays](ring-payments.md#a-full-corner-opposite-the-special-center).
  Both singleton ends facing the adjacent blocks are free.
  There is no incident flag or rejection and each end identifies
  its block and unique exceptional neighbor.

For the other special faces keep the [one-sided bounds](flank-prices.md#the-extra-cost-of-a-special-center).
The mixed and apex shortfalls were covered above without taking
an interior saving from $X$. At a full $AB$ take $\epsilon$,
otherwise $h\ge\epsilon$ suffices. The comparison with three
consecutive G opposite uses a separate saving on the side of
the missing flank, exactly as at 219.

## Totals

Each price check uses 3,648 failure and exception masks and
381 slot patterns. The independent calculation considers
18,775 simultaneous request choices, including all three rotations
with four doubles and 24 choices with shared interior payments.
The smallest multiple-failure margin is zero. The maxima of
the affine expenses fit at both six-direction endpoints.

With $Q=n-\delta$, $\delta=2[3\mid n]$, the cover has $8R+2F=84$,
$4\cdot84+24R=621$, and rich-line deductions $309,1325/2$ at
four and five. Keep
$$
 \overline J_9\le84Q-621-309t_4-66X,\qquad
 4\cdot54\le309,\quad160\cdot54\le66\cdot136 .
$$
For six directions the coefficients are $19H-30,142H-234$.
The allowance for a rich line through 218 is 160 with margin
at least 14. Thus
$$
 H_p=n^2-9n+50-(19n/2-71)p+(8+19p/2)\delta .
$$
