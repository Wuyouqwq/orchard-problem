# One missing ray and the numerical threshold 255

For $n=255,256,257$ we strengthen the [ordinary-center estimate](threshold-261.md)
and retain more information when eliminating the
[nine-unit price](threshold-258.md). The
[entry theorem](orchard_255.lean) applies to every $n\ge255$.
It assumes a reduction from real configurations and, for equality, a
lower witness. The [audit](geometry-audit.md) describes those hypotheses.
We use $\delta=2[3\mid n]$ and $Q=n-\delta$.

## The stronger ordinary-center estimate

Use the [six-direction prices](six.md) for $18\le p\le27$,
the [opposite cuts](credit.md), and separately the
[nine-unit cover](five-cover.md). Keep the same $H,q,s,r,R,G,U$ and
$T=H+1+q$. Prices here are in half units. Change just the ordinary
bonus and the split of the apex requests. The new bonus is
$$
 \beta=\begin{cases}
   G-T+3/2=r+3/2 & \text{six directions},\\
   G-T+s=5/4 & \text{nine-unit cover}.
 \end{cases}
$$
As in [the previous argument](threshold-261.md#the-last-two-boundary-requests),
put
$$
 P=R-G,\quad B=P+\beta/2,\quad D=(3P+\beta)/4,\quad
 F=1+4G-3R-\beta,
$$
$$
 Q_0=1-R+G+T/2-\beta-F,\qquad d=2Q_0+T-R .
$$
Use [the split apex rule](five-cover.md#local-payments) for **both**
accounts. At a no-failure ordinary center the rate for an isolated
exterior failure is $D-3/2$ for six directions and $13/8$ for the cover.
Call this rate $c$. For two incident exterior failures take $2D-c$
per request at the common neighbor. Two adjacent failures therefore
still give $4D$ in total. All the other ordinary transfers, including
those for three ordinary corners, follow [the face rules](ends.md#fitting-the-requests)
with this $\beta$.

For multiple failures reserve $\beta/2$ per unused side. For a single
failure with two requests, the mixed and two-apex costs fit since
$U+B+c\le R$ and $3+2c\le R$. Two boundary requests are handled by
the face surplus or opposite centers as before. A single apex request
fits since $G+c\le R$. With a single special request, $T+B\le R$,
while $G+B=R+\beta/2$. Write A for a special request at a regular
vertex with one failure and three G neighbors. Only this last case
has an unpaid $\beta/2$ for a single request. We do not assume that a
corner priced at $T$ has another $\beta/2$ to spare.

## A quadrilateral with an A end

Write the quadrilateral $XWYZ$ with $X$ special and $W$ of type A.
The other faces at $X$ are $XWA,XAB,XBZ$. The letter A in the list
of vertices denotes the vertex between $W$ and $B$. The D neighbors
of $W$ are exactly $A,X,Y$. Across $WY$ the triangle apex is G, so
$Y$ is regular and that side at $Y$ is unused. Apply the same
observation at $Z$ if it too is of type A.

* With multiple failures at $Y$ use its unused sides. With one failure
  and at most three G neighbors there, the price without a request is
  at most $R-\beta$. A request on $YZ$ can only be an apex request,
  because $Z$ is regular. Its ordinary apex, the next ray beside it,
  $Z$ and $W$ force four distinct D letters at $Y$. Thus $T+c+\beta/2\le R$
  pays even in this case. If both ends are A there is no such request.
* Suppose $Y$ has four G neighbors. Its two exterior triangle apices
  on the face edges are G. If $Z$ has multiple failures, use the unused
  side along $ZY$ there. Otherwise the two ends have **only** the two
  special requests from $X$, one per end. The two interior neighbors
  $A,B$ were allowed $G$ each at $X$. A failure at either of those
  neighbors saves its full allowance. In the remaining case the total
  debt, computed with price $G$ at each of $W,A,B,Z$, is $\beta$.

Each of the last four vertices has $X$ and its two neighbors in
the cycle $W,A,B,Z,Y$ as D neighbors. Call the remaining three rays
there its exterior slots. At most one G letter there saves at least
$G-U\ge\beta$. Two vertices with a missing G letter save at least
$2(G-T)\ge\beta$. If no letter is missing, the
[projective obstruction](pentagon.md) applies.

In the sole remaining case there is exactly one missing letter at
one of the four vertices, say $w$. Its two adjacent cycle vertices
have full exterior slots, so both exterior apices on adjacent edges
are G. This forces the missing letter to be the **middle** ray.
The exterior order at $w$ is $v,t,v'$ with $v,v'$ G and $t$ D.
Each isolated G receives at most one proposal by the
[arrival rule](../../docs/descent/one-sided-strips.md#pairing-flags). With no reservation
for three consecutive D neighbors their total token cost at $w$
is at most $r$. Thus the vertex costs at most $H+1+r=T-s$,
saving at least $\beta$ in either account.

## The one possible reservation

Only the six-direction count can need this last step. As in
[the separated-letter argument](threshold-261.md#two-separated-g-neighbors),
at most one of $v,v'$ needs a three-D reservation at $w$. If one does,
$w$ still costs at most $T$. We need another $3/2$.

At $t$ the neighbors $v,w,v'$ are consecutive by the triangles.
One of the next two rays, beyond $v$ or beyond $v'$, leads to a G
vertex. Indeed the G vertex needing the reservation has just the
three consecutive D neighbors and all its other neighbors are G.
Since $t$ is regular D it needs a consecutive D pair. Thus the two
remaining rays are D, adjacent to each other, and **all** its
neighbors are regular. Each of the three D neighbors is next to a G
ray. There is exactly one failed sector, at that adjacent D pair.
No boundary or apex request is possible there, and the
[exception for a failed join](chains.md#when-two-paths-have-a-common-end)
requires two failed sectors.

Its three G neighbors split as a pair and an isolated letter.
The usual cost of $t$ is at most
$$C=3+3q+q+r/2+3/2.$$
In the preceding face payments $t$ can be the opposite vertex $Y$
of another special quadrilateral. The unique failed sector permits
only one such face. If at most one end there is of type A, we have
$C+\beta/2+3/2\le R$. If both ends are A, both propose to $t$ along
the two sides of its failed sector. One proposal meets the two-letter
block. That block accepts a proposal and can receive only one, as
its other end meets the isolated D ray $w$. It costs at most $r/2$
in place of $q$. Now $C-q+r/2+\beta+3/2\le R$.
This leaves the required $3/2$ in every case.

There can be only one transfer out of $t$. Its only isolated D neighbor
is $w$, and $w$ has the unique exceptional neighbor $X$. This argument
uses the remaining regular allowance, with no second claim on a
token discount. The [endpoint calculation](check_corners6.py) checks
both affine endpoints and all multiple-failure masks. The
[separate ray test](audit_stars.py) checks 381 nonfull exterior masks
over the three prices and 64 cases for the intervening vertex. These
are checks of the stated local rules. Their realization in a real
arrangement remains a geometric argument.

## Budgets

The six-direction coefficient $8R+2F$ is $19H-3$, and
$4(8R+2F)+24R=142H-54$. The off-conic bound at the upper size 257
and price 18 is 192. The least spare on the rich-line deductions
is 120. Use the unchanged eight-unit cover for the conic cap.
For nine units the corresponding coefficients are $379/4$ and 694.
The deduction at four is $799/2$. Write $y=t_4$ and
$X=\sum_{i\ge5}\binom i2 t_i$. We obtain
$$
 \overline{J_9}\le379Q/4-694-399y-75X,
$$
$$
 \sum_C\overline{(M'_C-pj_C)_+}
 \ge n^2-36n+230-(19n/2-71)p+(35+19p/2)\delta .
$$
In particular $H_{18}=n^2-207n+1508+206\delta$. Use the same
[chains and repeat costs](chains.md) as before. The residual comparison
needs only $4\Phi\le399$, since $\Phi\le54$.

## Eliminate the internal nontriple count last

For a cubic with $m\ge161$ smooth originals and $k=n-m$ exterior
originals use the notation of [the scaled cover](threshold-258.md).
At $k=0$ use [the smooth proof](cubic.md). Take one system below
the mean and set $U=k(m-k+1)$. We have $g+2v\le2(Q-4)$ and $S\ge U+g$.
Thus $g+v\le Q-4+(S-U)/2$. Substitute this into the price inequality
before discarding $g$. It gives
$$80mk+85S+720b+72\nu\le 5V,\qquad V=2(759Q-5556)-U .$$
Use $W=9m+51$ to 165, $9m+21$ to 220 and $10m+120$ beyond.
The original inequalities $m(m-1)\le L+S$ and $15L\le Wb+45\nu$
now give
$$S\le S_1=\left\lfloor
 \frac{(V-16mk)W-2160m(m-1)}{17W-2160}\right\rfloor.$$
The [kernel proof](orchard_augment.lean) checks these eliminations.
The shift cutoff for [restoring the coset](augmented.md) is
$M=130-k$ at 255 and $131-k$ at 256 and 257. The remaining cases have
$m\ge194$. At $n=256,k=62$, the upper bound on failures is 8498
and $\lambda=127$ would require at least $127\cdot67=8509$.
The [independent check](audit_augment.py) finds this margin of 11
to be the smallest joint exclusion over the whole 255–266 scan.
It tests 43,741 losses and 160,767 outlier and hole counts.
The least reinsertion margin is 649, or 304 with the relaxed endpoints.

## Completing the size intervals

Use [the scaled direct comparison](threshold-258.md#the-direct-interval)
with the same $148,\ldots,155$, $x\le40$, fractions $c$ and $5/3$.
Put $J_2=\lfloor(379Q-2776)/2\rfloor$. This bounds the integral
**sum** of the two cover costs. In the expression for $R$ in that
comparison use $4J_2+Q-4$ in place of $9(85Q-620)$. This is also
the cost test at $156,\ldots,160$. The
[Lean calculation](orchard_scale_cost.lean) retains the original
sums before elimination. The [box comparisons](orchard_scale.lean)
use $J_2$ and $\lfloor J_2/2\rfloor$ for the repeated-path and
second-size tests respectively. At $N=\max(n,256)$ subtract
$9(256-4)=2268$ from each gross reserve for the reference comparison.
The divisibility term pays for the shift at $255$.

The 255–260 part of the [scale table](bands_scale.csv) contains 23
new boxes with 76 rows followed by the original 28 boxes with 104 rows. The
[direct verifier](check_mesh_range.py) with `--scale` checks 4,715
reference comparisons over these two blocks. The
[independent pass](audit_chain_range.py) recomputes all actual sizes
from the unrounded prices. The [rows for 255–257](every-scale-n.csv)
give 28,296 size cases, 87,288 reserve checks and 6,021 positive
quadratics. The least positive demand in those three sizes is
$373/20$. This establishes the numerical extension to 255 under
the indicated hypotheses. The [next step](threshold-252.md) adds
252–254. The current scale option verifies all three blocks.
