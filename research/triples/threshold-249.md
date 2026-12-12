# Two missing rays and the conditional threshold 249

The [numerical exclusion](orchard_249.lean) covers $n\ge249$.
See the [246 extension](threshold-246.md) for the next three sizes.
Here we take up $249,250,251$. Write $\delta=2[3\mid n]$ and $Q=n-\delta$.
We keep the [nine-unit price at 252](threshold-252.md), including
$\overline{J_9}\le377Q/4-692-392t_4-75X$ and the payment for at most
eight other smooth positions on a different cubic at an internal pivot.
All claims about real arrangements, point sets and allocations are subject
to the [reduction hypotheses](geometry-audit.md).

## A second transfer in the six-direction account

Take $18\le p\le27$ and $H=2+p/2$. Use the notation and charging
conventions of [the ordinary-center proof](threshold-255.md).
Thus $q=(H-2)/2$, $s=(H-5)/4$, $r=q-s$, $T=H+1+q$,
$G=3+3q+r$, $R=3+5q+r$. In this account alone choose
$$\beta=r+9/2,\quad B=R-G+\beta/2,\quad
  D=(3(R-G)+\beta)/4,\quad c=D-4.$$
An apex request costs $c$ at a single exterior failure and $2D-c$
per request at a double payment. Keep the proposal discount $s$ and
the [opposite cuts](credit.md). The ordinary baseline is
$F=1+4G-3R-\beta$. Write $Q_0=1-R+G+T/2-\beta-F$ and $d=2Q_0+T-R$.
The [corner test](check_corners6.py) checks the affine endpoints.

Use the [original face rules](ends.md#fitting-the-requests) with
$\beta/2$ per unused side at a regular vertex with multiple failures.
At one failure a mixed pair and two apex requests fit, as do single
nonspecial and single apex requests. Two boundary requests are covered
by the face surplus at length at least five, the two opposite special
centers, or the payment $d$ from the third ordinary vertex. The same
surplus at length at least five more than covers a single request.

On a quadrilateral $XWYZ$ with a single special request from $X$ at
$W$, the only debts when $W$ has just one failure are
$$
 \beta/2\quad\text{at three G letters (type A)},\qquad
 \eta=\beta/2-r\le3/4\quad\text{at two G letters}.
$$
Use the same prices at $Z$. Both $W,Z$ are regular. If $Y$ is
exceptional both have at most two G letters, so at most $3/2$ is
needed on the whole face. An ordinary $Y$ with just one failure and
no high neighbor would itself be special. Indeed the endpoints of
the failure are regular and an ordinary-ordinary edge needs a failed
face. This is already the two-request case. An ordinary with $f\ge2$
can reserve $3/2$ extra per failed sector because
$$1-fR+\max(G+2\beta,4\beta)+f(d+3/2)\le F.$$
Here use the [bound on transfers](threshold-252.md#unused-singleton-ends)
even with a high neighbor.

At a high vertex of multiplicity $i$ reserve $3/2$ per failed sector
for the direct claim as $Y$. An ordinary $Y$ with one failure and
a high neighbor can instead bill one such neighbor $3/2$. This uses
an edge incident with two triangular sectors at the high vertex,
since the failed sector at $Y$ has regular endpoints. Assign it the
following triangle in a fixed cyclic order at that high vertex. Thus
all these extra reservations use at most $2i$ sectors, costing $6i$
after doubling. The least remaining rich-line margin is 12 at $i=4$.

### A regular opposite vertex

If $Y$ has multiple failures its unused side along each debtor pays
the corresponding debt. An apex request along a common edge would
have gone to both endpoints. With one failure, a request on the other
side is an apex request and forces at least four D letters including
an exceptional neighbor at $Y$. Now $T+c+\beta/2\le R$ suffices.
If $Y$ has no request and at most three G neighbors then only the
split three-G case needs care. Its cost is at most
$$C=3+3q+q+(r+3)/2.$$
With at most one A end, $C+\beta/2+\eta\le R$. With both ends A, both
propose along the failed sector. The two-letter block receives exactly
one proposal since its other adjacent D is isolated. It accepts and
costs $r/2$ in place of $q$. We have $C-q+r/2+\beta\le R$.

Suppose finally that $Y$ has four G neighbors. Both exterior triangle
apices along $YW,YZ$ are G. A multiple failure at one end leaves an
unused side paying any debt at the other end. Otherwise $W,Z$ have
just the special requests from $X$. Let $XWA,XAB,XBZ$ be the other
faces at $X$. There is a total debt $\beta$ when $W,A,B,Z$ are all
priced at $G$. A failure at $A$ or $B$ saves its full charge to $X$.
In the remaining case consider the exterior slots in order around
$W,A,B,Z,Y$ as in [the pentagon](pentagon.md). At $W,A,B,Z$ the
three slots are a shared apex, a middle letter and a shared apex.
With at most one G in a block the saving $G-U$ suffices. A block
with two G saves at least $G-T=r$, so three such blocks suffice.
The full case is excluded by the projective obstruction.

### One or two affected blocks

If an affected block has two full neighbors, its missing slot must be
the middle one. At the vertex $w$ the exterior letters are $v,t,v'$
with $t$ D and $v,v'$ G. The [free end](threshold-252.md#unused-singleton-ends)
at a full neighbor gives $2s$. The two isolated G letters at $w$ cost
at most $r$ if neither needs a consecutive-D reservation. The total
saving is then at least $r+2s+q-r\ge\beta$.

If one needs the reservation, say $v'$, use the
[intervening vertex](threshold-255.md#the-one-possible-reservation)
$t$. Its order is $v,w,v',g,h,e$, with $g$ G and $h,e$ D. Indeed
the reservation requires the G flank $g$ and then $t$ needs a D pair.
All its neighbors are regular, with exactly one failed sector between
$h,e$. At $v$ the order starts with four D letters $a,w,t,e$, where
$a$ is the full neighbor of $w$ on that side. Hence $v$ has a singleton.
In particular the isolated letter $v$ at $t$ needs no consecutive-D
reservation. It costs at most $r/2$, saving $3/2$ from $C$ even when
$t$ also has the opposite-vertex obligations just discussed. No request
or failed-join payment is possible at $t$. Its isolated D neighbor
$w$ determines $X$ uniquely. We may use this $3/2$ together with the
free end $(a,v)$, since the latter spends singleton capacity and the
former spends the regular bound at $t$. Now $r+2s+3/2\ge\beta$.
This also handles two nonadjacent losses by choosing just one.

Two adjacent affected blocks leave two cases.

* If they have a common missing apex, each remaining pair of G letters
  is consecutive. The other full neighbor proposes, so the pair
  accepts one and pays at most $r$ even allowing a second arrival.
  The two savings total at least $2(r+q-r)\ge\beta$.
* Otherwise both middle letters are D. At their common G apex the
  two middle letters flank the two adjacent cycle vertices in ray
  order. These four D letters force a singleton. Neither affected
  block proposes across the common edge, so at each block this isolated
  G costs zero. The other isolated G costs at most $(r+3)/2$.
  Thus $2(r+q-(r+3)/2)\ge\beta$.

The [independent ray test](audit_stars.py) checks 254 nonfull masks
and 32 split payments over both endpoints. These checks assume the
incidences of the given arrangement. The resulting coefficients are
$8R+2F=19H-9$ and $4(8R+2F)+24R=142H-78$. The demand is
$$ n^2-30n+206-(19n/2-71)p+(29+19p/2)\delta. $$
In particular $H_{18}=n^2-201n+1484+200\delta$.

## A restriction from an intermediate overlap

Take $m\ge161$ smooth originals on an integral cubic and $k=n-m$
outside. Use the [cover bounds at 252](threshold-252.md#prices-and-the-first-bounds),
including the change at $k=55$. The smooth and uniform cases are
unchanged. In the other cases $186\le m\le207$, $44\le k\le64$.
Use $D$ for the upper bound on completion failures, $g$ for the actual
ordered internal nontriple count and $M=133-k$. For a translation with
loss $x$ put $y=m-x$. The [disjoint rectangles](uniform.md) give
$$ xy\le D,\qquad (x-2k-2)y\le g .$$
They imply $x\le M$ or $x\ge m-8$ except in 196 numerical cases.
In each of these cases the [Lean scan](orchard_density.lean) gives
$$
 186\le m\le195,\quad55\le k\le64,\quad56\le y\le78,\quad
 m-\lceil y/2\rceil\le159,\quad 4D+1452<m^2 .
$$

Fix such a translation. We bound the number $u$ of recognised directions
in a class of $j$ original paths on this cubic. Use the
[class labels](labels.md), refining by runs and by literal sums for
incomplete orbits as [at 252](threshold-252.md#what-intermediate-overlap-does-to-a-class).
The required alternatives are
$$
 2u\le j^2+3,\quad 3u\le2(m-7)^2
 \qquad\text{or}\qquad
 3u\le2j^2,\quad u\le90j .
$$

### Complete orbits

A class using only one or two full orbits uses at most
$\max(2y,m-\lceil y/2\rceil)\le159$ positions. Indeed a translated
full orbit meets another in full or is disjoint. The ordinary rates
of [the allocation](threshold-258.md#different-numbers-of-positions-at-the-two-types-of-pivot)
give at most $\max(409,3\cdot159-33)/5\le90$ per path.
For one orbit use the increasing-chain bound and $j\ge3$ when
$u>0$. For two, write $r$ for the users on the first orbit and $t$
for the users on the repeated one, counting double users there twice.
We have $r+t\le j$ and $u\le3rt$ by cross pairs. If there are $s$
different users on the repeated orbit, $w$ of them double, then
$t=s+w$. The [bipartite bound](labels.md#5-two-complete-cosets) gives
$$ u\le3(s^2-(s-w)^2/2)\le3t^2/2.$$
Use the cross bound for $2r\le t$ and the latter bound otherwise.
Both yield $3u\le2j^2$ as checked in the lemma on two cycles.

### Incomplete classes

Use $2u\le j^2+3$ from the three labelled sets. We next justify
$3u\le2(m-7)^2$ independently of $j$.

1. If all orbits are incomplete, fix the multiset of runs and the
   literal sum. With three distinct runs there are at most $(m^2+3)/12$
   rows by increasing chains on the three position sets. With one
   run of length $l$ and two partners from a second run of length $t$,
   subtract three from the larger repeated rank. The two ranks are
   distinct in $[1,t-5]$, since endpoints are excluded and the gap
   was at least four. Both permutations have the same adjusted sum.
   Write $a=l-2$, $b=t-5$. The number of ordered solutions is at most
   $ab-\lfloor a^2/4\rfloor$ when $a\le2b$, and $b^2$ otherwise,
   by summing the $a$ largest pair counts. Thus $u$ is at most three
   times this bound, at most $3(m-7)^2/5+3$.

   A single incomplete run has length at most 160. Otherwise its step
   loses at most $m-161+1$ positions. Adding the step to a translation
   of loss at most $M$ still gives loss less than $m-M$, since
   $2M+1<161$. The first rectangle excludes $M<x<m-M$ here, as is
   also checked by the scan. Thus every multiple has low loss.
   These multiples form a finite subgroup, since each is a difference
   of originals. The run lies in a coset with $u_0\ge161$ members
   and $s=m-u_0\le34$ outside. Our exceptional translation is outside
   this subgroup, so $2s\ge y$ and $s\ge28$. The coset must be closed
   under completion because $u_0(u_0-s)>D$. Now every outsider has
   at least $u_0-s$ failures by pairing it with retained members.
   This gives $g\ge s(u_0-s-k-1)>494$, impossible.
   For a run of length at most 160 apply the
   [ordered rank count](threshold-252.md#what-intermediate-overlap-does-to-a-class)
   to the run alone, giving $u\le\lceil3\cdot152^2/4\rceil$.

2. A complete orbit with two separate incomplete runs of lengths
   $a\le b$ has $a+2b+1\le m$, since the step order exceeds $b$.
   Here $u\le6(a-2)(b-2)\le2(m-7)^2/3$.

3. It remains to treat two orbits $P,Q',Q'$ with exactly one full.
   Use $p,q$ for their populations and $s=m-p-q$. Work modulo the
   step subgroup, where $\kappa=P+2Q'$. If $2(P-Q')=0$, the
   exceptional translation preserves their union or sends it off
   itself. In the former case $y\ge2\min(p,q)$, since the larger
   orbit is full. Otherwise $y\le2s$.

   If $2(P-Q')\ne0$, every pair in $P$ completes in a third orbit.
   Pairs of $Q'$ with the $s$ outsiders complete outside these two
   orbits. These give at least $p(p-s)+2s(q-s)$ ordered failures.
   If $q>p$, pairs of $Q'$ give at least $q(q-p)$ more. If $p>q$,
   pairs between the two orbits give at least $2q(p-q)$ more,
   since the completion of a mixed pair belongs to the repeated
   orbit. Adding just $q(q-p)$ in either case yields
   $$D\ge m^2/4+3(q-p+s)^2/4-3s^2.$$
   Thus $s\ge12$. This uses the outsider rectangle at the repeated
   orbit, where no completion can fall back into either orbit.

   In all cases either $s\ge12$ or $\min(p,q)\le39$. With $Q'$ full
   use $u\le6\lceil(p-2)(q-7)/2\rceil$. With $P$ full and one
   repeated incomplete run use $u\le3(q-5)(q-6)$. Both fit the
   required bound. The [independent check](audit_density.py) tests
   all population sizes and the original orbit inequalities.

### Combining the classes

Write $C=\max(22052,\lceil2(m-7)^2/3\rceil)$. With $b\le280$ paths
and $M_0$ total recognised directions we have
$$ M_0\le90b \qquad\text{or}\qquad M_0\le C+47(b-210). $$
Indeed a class costing more than $90j$ has $j\ge180$. Use $2t^2/3$
for all others together, $t=b-j$. If $j\ge210$ then $t\le70$
and this costs at most $47t$. Otherwise $t\le100$ and
$2t^2/3\le47t+67(210-j)$ since $t-70\le210-j$. But the large class
then has $(j^2+3)/2\le22052-195(210-j)$.

Use the [same lower bound and budget](threshold-252.md#a-single-large-class-suffices)
$T=\max(xy-m,k(m-k+1)+\max(0,(x-2k-2)y))$,
$P=5(2(755Q-5540)-k(m-k+1))-80mk-85T$. Set $L=m(m-1)-T$.
The [integer proof](orchard_density.lean) gives
$$P<281\cdot720,\quad98P<720L,\quad
 55P+720(C-47\cdot210)<720L.$$
Both alternatives contradict $720b+72\nu+85(S-T)\le P$ and
$L\le M_0+8b+3\nu+S-T$. The independent dynamic program over every
partition of the path count gives at least $820/3$ spare, attained in
its relaxation at $(n,k,x,b)=(250,61,124,279)$.

## From low loss to few holes

Now $2M<m-8$, so low loss gives a finite subgroup. Use the
[coset argument](augmented.md#reaching-the-coset) with
$m-8-\lfloor D/m\rfloor-k-1$ internal nontriple partners per outlier.
There are at most six outliers and $(m-6)(m-12)>D$. Write $s$ for
their number, $u=m-s$, $r$ for the number of holes, and $B\le D$
for failures on the retained set. Let $\mathcal E$ count quadruples
of retained points with equal pair sums. Counting differences, every
translation in the subgroup has at least $u-M$ retained overlaps.
The translation losses sum to $ur$, so
$$ ur\le M(u+r),\qquad
 \mathcal E\le u^3-ur(u-M). $$
Counting sums separately according to whether the completion is
retained or missing, Cauchy gives
$$ r(u^2-B)^2+uB^2\le ur\mathcal E. $$
When $r>0$, multiply by $M$, use $M(u+r)\ge ur$ on the square term
and divide by $ur$. This gives $uMr(u-M)\le2uMB-B^2$.
Adding $(3B-2uM)^2$ to nine times the resulting nonnegative
difference yields
$$
 9r(u-M)\le6B+4uM,\qquad
 r\le V=\left\lfloor\frac{6D+4mM}{9(m-6-M)}\right\rfloor .
$$
Both hold when $r=0$ as well. The
[augmented reinsertion margin](augmented.md#an-inequality-on-the-enlarged-real-configuration)
at $u=m-s$, $\ell=k+s$ is bounded below by
$$
 mk-k^2-9m-3k+13+6\min(0,n-4k-6)+r(2m-3k-33-2r).
$$
Indeed the terms to bound are $s(n-4k+6-2s)$ and $r(30-5s)$.
The two endpoints $0,V$ give at least 834. The [independent pass](audit_augment.py)
checks all 11,850 translation losses and 57,001 pairs of outlier
and hole counts for these three sizes. With the original two Cauchy
terms and $B\le D-2s(u-s)$, it retains 40,118 pairs and obtains a
minimum of 5,120.

## Smaller smooth sets

Use the [payment proof](threshold-258.md#reducing-the-smooth-cap-to-155)
with $J_2=\lfloor(377Q-2768)/2\rfloor$ bounding the sum of the actual
nine-unit costs and $4J_2+Q-4$ in the available amount. This excludes
$155\le A\le160$. At $148\le A\le154$ and $x\le42$ use the
[mixed comparison](mixed.md) $7e'\le7Y+12O$. Use the same profile
fractions $c$ as in [the direct interval](threshold-258.md#the-direct-interval).
Then $3(1-c)\le12/7-c$ gives
$$ H_{18}\le cZ+(12/7-c)R/d $$
in the notation of that interval. The [direct check](orchard_scale_cost.lean)
excludes all 21 inputs, with least slack
$3924316631/45045000$ at $n=250,A=154$.

For the other comparisons use $N=\max(n,250)$ and the reference
transfer $15(250-4)=3690$. The [15 new boxes](bands_scale.csv) have
47 rows. All boundary joins, sizes, scaled prices and positive
quadratics are [checked by Lean](orchard_scale.lean). The independent
[actual-size replay](every-scale-n.csv) has 28,296 cases, 65,637
reserve checks and 3,672 positive quadratics in these three sizes.
The least positive demand is $381/5$.
