# Charging a forced double beside an ordinary center

Apply the [two cut systems](six.md) in half units on their mean.
Use the [ordinary triangle lemma](flanks.md), including its priority
rule on accepting a proposal. The [rational check](check_flanks.py)
and the [independent calculation](audit_flanks.py) check costs.
The incidence arguments are part of the proposed geometric reduction.

## One G and a cut endpoint

For the nine-unit cover only, consider a regular D vertex with
**exactly one** G neighbor. At its isolated G increase the
[rejection credit](short-payments.md#a-larger-saving-at-an-isolated-g)
from $3/4$ to $r/2=15/16$ per arrival. No arrival then costs
anything to the recipient.

Work in the sum of the two systems. At a G cut between two paths
charge at most half a vertex on each skipped incident path for the
cut. If both paths skip it they pay one in total. If at least one
is retained the column is covered already. Earlier short credits
counted both endpoints in full. As before the rejecting single on
$bv$ has no coincident cut on its side and points toward a D within
two edges. The path to that D costs at most $3-1/2$, leaving
$2\ge15/8$. An intervening cut gives cost at most two even at the
old rates, leaving $5/2\ge15/8+1/2$ with the other possible credit.
Two new claims cannot face each other across this path, as in the
original proof. With credits in both directions on the same token
the base run price suffices and $2r\ge15/8+1/2$ even if inactive.
Both rejecting blocks in the [two-way transfer](opposite.md)
have at least two G letters. In particular they cannot need this
increase on that inactive allowance.

## Prices

Use the cover from [222](opposite.md) and the six-direction account
from [231](exposed.md). Write $H=9/2$ for the cover and $H=2+p/2$
for six directions with $18\le p\le27$. Keep the respective
$q,s,r,G,T,K,R_0,\Delta,R,\beta,B,Q_0,d,\eta$ of those proofs.
In particular $h=G-T$, $B=R-G+\beta/2$ and $\eta=\beta/2-h$.
Keep also $\tau,P,I=P+r/2-\tau,L,m_0$ at blocks with at least
two G letters. Put $a_0=q-r/2$.

| Account | One G, $U$ | New saving $\epsilon$ | Single apex $c$ |
|---|---:|---:|---:|
| Cover | $17/4$ | $3/4$ | $37/16$ |
| Six directions | $3+(H-2)/2+r$ | $3/2$ | $r/2+3+(H-11)/8$ |

The ordinary allowance and the rate per double request are now
$$
 F=1+4G-3R-\beta-\epsilon,\qquad
 c_2=(3(R-G)+\beta+\epsilon)/2-c .
$$
For two adjacent exterior failures use $1+G-2c-2c_2=F$.
The [ordinary edge transfers](exposed.md#transferred-edges-and-multiple-failures)
to centers with an ordinary neighbor now cost $t=\beta+\epsilon$.
There are still at most two at a paying ordinary vertex. The two
one-failure bounds are $1-R+T-t$ and $1-R+G+T/2-Q_0-t$.
For $2\le f\le4$ check both
$$
 1-fR+\max(G,T/2+2t,2t)+fd\le F,\qquad
 1-fR+\max(G,T/2+t,2t)+f(d+2\eta)\le F .
$$
Keep the high-vertex rule with $A_0=1+G+T-F$, $B_1=1-R+2G-F$.

At a regular vertex with several failures keep the unused-side
allowance $\beta/2$ and the [release at two special requests](opposite.md#prices-and-faces)
of $3/4$ in the cover. The [six-ray masks](check_exposed.py)
use the new apex and one-letter rates. Keep the regular face
comparisons of the respective proofs. In particular, for the
cover a single nonfull corner alone on a regular quadrilateral
cannot have an apex request. An opposite isolated pair with
its link costs at most $K+m_0$. The split costs $C_0,C_1$ below
include their links before paying for the face. Long faces and
two boundary requests use the same comparisons, including
$2Q_0+T-R\le d$ and $2B+T-R\le3R/5$. With two special corners
the two discharged full allowances suffice even for
$2B+T-R+\epsilon\le G$ at each end.

## The extra cost of a special center

Use $XWYZ$ and $XWA,XAB,XBZ$ as in the [incidence proof](flanks.md).
Together the two special boundary requests and the allowances at
the untouched interior rays would give $1-R+2G-2B=F+\epsilon$.
One must save $\epsilon$ even when the failed face has no other
debt. Whenever $A,B$ are full the forced double at $AB$ supplies
this. If an interior neighbor has a failure it saves $G$.
Otherwise any interior deficiency saves at least $h\ge\epsilon$.
Use this argument also for long faces, an exceptional opposite
corner and multiple failures at an end or at $Y$. The unused
sides and the supplements there have not used these interior
savings. If a full $G$ is saved it covers even
$\beta+\epsilon+\Delta$. For the exceptional opposite rule use
$2\eta\le G$ as before.

The [mixed request](exposed.md#mixed-requests) at $W$ with $A$
deficient can need part of this saving. The cases with no G,
a nonspecial request, a deficient $A$ and a full $A$ use
$$
 \max(3+B+c,\ U+Q_0+c,\ U+B+c-h+\epsilon,\ U'+B+c)\le R
$$
where $U'=U$ for the cover and $U'=3+(H-2)/2+I$ for six
directions with the arrival from $A$. Thus a deficient $A$
still leaves $\epsilon$. A second use is at $B$. With one
apex request at $Y$ use
$\max(T+c+\eta,T-s+c+\beta/2,U+c+\beta/2)\le R$ as before.

Suppose that $Y$ has one failure, no requests and at least
one missing outer flank. A link requiring both flanks is then
impossible. For at most two G use
$$
 \max(K+2\eta,K+\beta-G+U,\max(T,H+1+z+I+P)+\beta/2+\eta)\le R
$$
with $z=1$ for the cover and zero otherwise. Two full ends would
force both flanks. For three consecutive G suppose the missing
flank faces $W$. With at most one G at that end use $U+\beta\le R$.
Otherwise $W$ has a pair. Use
$G+\beta/2+\eta-\min(h,a_0)\le R$ as in the
[missing-flank argument](short-payments.md#fewer-g-letters-at-the-opposite-vertex).
When $A$ is full its proposal to $W$ is accepted just once,
leaving $AB$ or the deficiency of $B$ for $\epsilon$.
When $A$ is deficient use its saving here. If $B$ or $Z$ is
deficient there is a second $h$ left, and if both are full
use the forced double at $BZ$.

## Both outer flanks are G

We can now suppose $Y$ full, split, or with just two opposite
isolated G. Both ends have a single failure and just the boundary
request. There are no interior failures. Use the seven bits in
order from the middle of $W$ through the middle of $Z$, including
the three shared flanks. The [relaxed pentagon obstruction](threshold-246.md#the-two-middle-letters-at-the-opposite-corner)
excludes seven ones in all three cases.

Begin with four allowances $G$ and require a saving of
$\beta+\epsilon+C_Y-R$. Use the following costs at $Y$.

* Four G cost $R+\Delta$.
* In a split let $W$ face the isolated side. Use $C_1$ if $W$
  is full and $C_0$ otherwise. Subtract $a_0$ if $Z$ is full.
  These are the [split rates including the transfer](opposite.md#prices-and-faces)
  in the cover and [the corresponding six-direction rates](exposed.md#a-missing-middle)
  in the other account.
* Two opposite G cost $T+m_0$ in the cover and at most
  $H+1+2P+(r/2-\tau)([W\text{ full}]+[Z\text{ full}])+m_0$
  for six directions. The two full neighbors counted here
  propose at separate letters. Additional arrivals in the latter
  account cannot increase the cost.

For each shared G flank between two G middles with at least one
full block, take $\epsilon$ by the [forced double](flanks.md).
Indeed both full blocks propose to each other. A nonfull
recipient in such a pair must be $A$ or $B$, since both
outer flanks are G. It accepts by the priority rule.
For each block with three, one or zero G use $G,U,3$ respectively.
For two G start at $T$ and refine by the following rules.
In counting full neighbors count $Y$ only if it has four G.

* A consecutive pair with a full neighbor saves at least $q-r$.
  If the block across the missing flank also has a G middle the
  missing apex cannot send, by the [missing-flank proof](exposed.md#a-full-opposite-corner-and-the-two-possible-transfers).
  The pair saves $a_0$. When a shared missing flank separates
  two such pairs, use $m_0$ once from the
  [opposite isolated letters](exposed.md#a-missing-shared-flank)
  at this apex.
* For a missing middle use $T-q+P+j(r/2-\tau)$ with $j$ full
  neighbors. At most one reservation is needed. A nonfull
  neighboring block cannot propose here. Its G letters number
  at most two and its other side faces the central configuration.
  At a nonfull $Y$ the only other D ray that might propose is
  isolated.

Use three further savings from the same earlier proofs.

1. With $Y$ full and just one missing middle among four otherwise
   full blocks take
   $\min(2s+L,4s+P+2s[\text{cover}])$. The first amount uses the
   transfer from a split, the second the two D flanks and the
   released reservation. The extra $2s$ in the cover uses the
   opposite cuts.
2. With $Y$ full and two missing middles in otherwise full blocks
   take $2s$ once. For adjacent missing middles use a free end
   toward a full neighbor, or the [six D rays at the common G](ring-payments.md#a-full-corner-opposite-the-special-center).
   Separated ones each have two full neighbors.
3. At a split in the six-direction account with only $Z$ deficient,
   take $2s$ beside its missing middle, at the full neighbor or
   [the unproposed pair](threshold-246.md#the-two-middle-letters-at-the-opposite-corner).

These uses require four consecutive D rays at their G vertex.
The forced double never takes that vertex. The two computations
check all $3\cdot127$ cases, with one computing savings and the
other summing the actual block costs in sixteenths. They also test
3,648 failure and exception masks at each price, with 19,992
choices of requests in the second calculation. Every selected
bill is affine in $H$ on the six-direction interval.

## Resulting coefficients

Write $\delta=2[3\mid n]$, $Q=n-\delta$. In the cover
$8R+2F=85$, $4\cdot85+24R=625$. The deductions at four and
five are $323,1365/2$. Thus
$$
 \overline{J_9}\le85Q-625-323t_4-68X .
$$
Here $4\cdot54\le323$ and $160\cdot54\le68\cdot136$.
For six directions the coefficients are $19H-27$ and $142H-222$.
Through 221 the rich-line allowance is 163, leaving at least 44
at the tested rates. The demand is
$$
 H_p=n^2-12n+62-(19n/2-71)p+(11+19p/2)\delta .
$$
