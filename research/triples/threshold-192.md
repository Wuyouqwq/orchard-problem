# Signed prices and adjacent mixed triples at 192

The [entry theorem](orchard_192.lean) treats $192\le n\le203$ and then
uses [204 onward](threshold-204.md). It proves a conditional numerical
upper bound and a conditional equality. The real configuration still
has to supply the geometry, the allocation inequalities and the lower
witness listed in the [audit](geometry-audit.md).

Two constructions make the larger step possible. For small and
intermediate cubics keep the path bills **with their signs** until
they can be combined with coverage of the same directions. For larger
cubics count the internal points required on the first rows of a
strip by the two neighboring directions at an exterior pivot.

## Common accounts

Suppose there is a violation. Write $\delta=2[3\mid n]$, $Q=n-\delta$,
$f=Q-4$, $E=2f$. There are $e=f-D$ unordered defect pairs, $D\ge0$.
The line cap is 20 by $\binom{21}2>199$. The conic bound
$a(a-1)\le a(n-a)+2n$ gives $\max(60,20+a)<n-7$ here. Use the
[all-smooth](cubic.md) and [uniform](uniform.md) arguments first,
including a singular original as exterior. In particular we have an
original off every integral cubic. These estimates and the pencil
test for $n\ge36$ give the preliminary exclusions for the strips.

Take the [same two systems of cuts](components282.md#common-cuts-and-integer-rounding)
in both accounts. A bar means the average over those two systems.
A long path has at least six columns. For the cover take every path
of length at least five. Charge nine per path and one per uncovered
partner at a pivot. The [far-edge cover](far-edge.md#numerical-consequences)
and the [ordinary transfer at price 18](threshold-207.md#ordinary-transfers)
give the reference amounts
$$
 J=82Q-601,\qquad H=n(n-1)-173Q+1268 .
$$
The actual cover bills satisfy
$\overline{J_i}\le J-82D-\sum_{i\ge4}d_i t_i$,
where $d_4=305$ and $d_i=64\binom i2$ above four. The unspent amount
$82D$ follows by retaining the actual number of defects in the Euler
calculation. In the six-direction account the corresponding deductions
for rich lines, before any reducible payments, are
$$
 e_i=171\binom i2+48i-576 .
$$
Indeed $R=24$, $G=39/2$, $F=-19/2$, $A=93/2$, $B_1=51/2$
in the [exceptional costs](six.md#regular-and-exceptional-costs).

On a largest integral cubic $C$ write $I$ for the $m$ smooth originals
and $k=n-m$. Put $g,g'$ equal to the ordered internal and exterior
defect counts, $z$ equal to the unordered cross defect count,
$R=g+g'$. Thus $R+2z=E-2D$. Let $L,O$ be six times the pure internal
and pure exterior exact triple counts. A mixed triple is heavy for two
internal points and light for one. Let $B,l$ be **twice** the numbers
of heavy and light triples respectively. The [cut identities](defect.md) give
$$
 B+l=mk-z,\qquad l+O+g'=k(k-1),\qquad B=U+O+g'-z,
 \qquad U=k(m-k+1),
$$
$$
 L=K-W,\qquad K=n^2-3mk-4-\delta,\qquad W=3R/2+O+D.
$$

## Combining two signed payments

Use [ordinary recognition](six.md) with three assigned interiors and
at least one deep pivot. A recognition on an integral cubic uses the
same cubic at all three pivots. On each integral cubic join long paths
as in [the end rule](chains.md). Keep **all** the chains, even when a
chain recognizes nothing. Let $j$ count them, $w_0$ count directions
on recognized triples, and $w=\max(0,w_0-6b)$ for $b$ failed joins.

For a reducible long path retain the original path and count its own
two directions at each of its recognized triples. Initially use the
original number of long paths on every cubic. The mean of the sum of
recognized directions **minus 18 per long path** is at least $H$
plus the rich deductions, allowing the failed-join payments. To see
the sign, in the [whole-triple count](six.md#a-whole-triple-with-an-interior-column-at-every-pivot)
each long path already has nine half-units committed. The unrecognized
vertices and all exceptional vertices have separate payments. Only
skipped paths or redundant cuts can fund the short-path credits.
Subtracting the committed amount in full gives the signed inequality
before replacing any excess by a positive part. At each failed join
the [opposite failures](chains.md#when-two-paths-have-a-common-end)
leave three additional half-units after the other demands are met.
This permits subtracting six directions. Capping that subtraction or
replacing the path count by the smaller chain count increases the sum.

Assign each covered column once per pivot, preferring a long path
and always keeping an interior assignment. Define $c$ in either of two ways.

* With all curves retained, count all assigned directions on long paths.
* With $C$ reserved, count only assigned directions at mixed triples.
  This gives $c_C=0$.

In each system with $b_6$ long paths, $b_5$ length-five paths and $u$
uncovered ordered partners, $J_i=9(b_5+b_6)+u$. Defective directions
are uncovered. In the all-direction case
$$
 \sum c-10b_6\ \ge\ n(n-1)-10J_i/9+2e/9.
$$
In the mixed case there are $3(mk-z)$ directions, all on exact triples.
Of these at most $10b_5+u-2e$ miss a long path. Thus
$$
 \sum c-10b_6\ \ge\ 3(mk-z)-10(J_i-2e)/9.
$$
Replacing $b_6$ by the chain count is again safe. In the mean one may
put $e=f$ on the right, using $82D$ in the cover saving, and $z\le f$.
Write the resulting bounds, without the rich savings, as
$$
 R_0=n(n-1)-(10J-2f)/9,\qquad
 R_1=3(mk-f)-10(J-2f)/9.
$$

### Paying for reducible paths in the sum

Take $0\le\lambda\le19/40$. Add $\lambda$ times the second payment
to the first. The rich deductions now available per line of size $i$
are $e_i+(10/9)\lambda d_i$. Call a point rich when on a line of
size at least four. At most 132 points are rich since
$3i\le2\binom i2$ and $e\le199$.

By the [factor tests](../../docs/descent/one-sided-strips.md#a-strip-with-only-four-seed-rows)
the pivot of a conic-plus-line path off the conic is rich. At such
a pivot all these paths together can have at most $132-4$ recognized
directions towards rich partners. The other points of one rich line
through it are unusable. On a reducible recognized triple each of the
directions from these pivots to a nonrich partner can be paid for by
one extra direction at its target. Indeed the target has two
directions and must be using a different type of path. At the rich
pivot the combined cost left, if any of its off-conic paths occur,
is therefore at most
$$
 (128-18)+\lambda(203-4-10)=110+189\lambda .
$$
Pay this per incidence with a rich line.

Every other reducible long path has a line with $i\ge6$ originals
supplying at least one partner at every column. Pick one such line.
For $v$ assigned columns there, count up to $4v$ directions including
the extra payments, and at most $2v$ in coverage. If $v>0$ the positive
part per assigned column is at most
$[4+2\lambda-(18+10\lambda)/i]_+$ since $v\le i$. At most $ni$
columns choose a given line, by single assignment of the directed
pairs. For every $4\le i\le20$,
$$
 i(110+189\lambda)+203[\,i(4+2\lambda)-18-10\lambda\,]_+[i\ge6]
 \le e_i+(10/9)\lambda d_i .
$$
Convexity suffices for checking both endpoints. The [exact check](check_blend.py)
leaves at least $697/180$.

Consequently, for either choice $d=0,1$ and on integral curves only,
$$
 \sum\overline{w-(18+10\lambda)j+\lambda c}\ \ge\ H+\lambda R_d .
 \tag{1}
$$
In the first choice we can also increase the coefficient of $j$ by
$\nu\ge0$ and subtract $\nu J/9$ on the right since the mean chain
count is at most $J/9$. One system reaches each combined lower bound.
That system can depend on the price.

## Pricing one curve

For $a$ smooth originals use the [mesh diagonal](mesh.md)
$D_a=a(a-3)+6-Q(a)$, taking $Q(a)=0$ below 42. We have
$c\le D_a$ in the first choice. The proof of the mesh loss excludes
directions even at ends. For both choices $c\le(a-3)j$. Each pivot
and the two first rows are distinct from all central partners. This
still holds through joins since a common first row identifies the
unordered step and hence both first rows.

For $a\ge42$ take $E_a=\max(w-18j)$ and $\rho_a$ the largest $w/j$
rounded **up** to a multiple of $1/500$, from the [mesh vertices](curves_mesh.csv).
Then $w\le18j+E_a$ and $w\le\rho_a j$. For the rate, apply the profile
at price $\rho_a\ge18$. Classes below 18 per chain can be discarded
even for this conclusion, as their contribution to that excess is
nonpositive. For $25\le a<42$ use the short allocation rates in
[the size table](orchard_blend_data.lean) and $E_a=0$. Both orientations
of the allocation check use six units on every positive label row.
They start at 13 with rate nine through 24. A long integral path uses
at least 15 smooth originals including the first rows. For $a\le24$
we may omit the entire contribution since $9+\lambda(a-13)\le18$.

When reserving $C$, put $c=0$ on it. For another curve $A$ use $i$
smooth members from $I$ and $s$ from its complement. Then $i\le9$,
$a=i+s$, and at most $is/2$ mixed triples can be formed on the curve.
Assign
$$
 T_A=Y_A+O_A+\tfrac32 v_A ,
$$
where $Y_A,O_A$ count directions on ordinary recognitions on pure
internal and pure exterior triples respectively. Here $v_A$ counts
chain ends at exterior pivots on pure exterior triples. By the
[four-end bound](mixed.md#counting-end-positions), these triples are
unrecognized and pay for at most four ends across all curves, including
shared ends. A foreign pure internal recognition cannot share an end
or an interior assignment on $C$. Thus
$$
 w_C+4j_C+\sum_A T_A\le K .
$$
If $w_C=0$ set $j_C=0$ in this comparison and on the left of (1).
This increases that left side. The other curves retain all chains.

For $a\ge25$, put $d_a=27(a-9)$. We have
$$
 c_A\le3is\le d_a,\qquad w_A\le T_A+d_a .
$$
A further bound uses the number $j_o$ of chains at exterior pivots.
A mixed column at such a pivot needs an internal partner, giving at
most 18 mixed directions per chain. Every distinct end uses an internal
partner unless paid by $v_A$. With $t$ recognized mixed triples and
$b$ failed joins the internal slots give $2t\le7j_o+v_A+b$.
The full deduction $6b$ applies when $w_A>0$, so
$w_A\le21j_o+2T_A$ in either case. Subtract the loss of $a-21$
per exterior chain from the bound $(a-3)j$ to get
$$
 21c_A+(a-21)(w_A-2T_A)\le21(a-3)j_A . \tag{2}
$$
This step is useful for the many small curves that might otherwise
cover mixed directions cheaply.

### Combining the prices over the incidence matrix

Use **one** incidence family for every price, including all integral
cubics with at least 25 smooth originals. It is finite by Bézout.
For $m$ through 71, 75 or 79 according as $n$ is in $192$–$194$,
$195$–$197$ or $198$–$203$, retain all curves. Use (1) with $d=0$.
For larger $m$ through 124 reserve one largest curve and take $d=1$.
Every other size satisfies
$$
 a\le\min\left(m,\left\lfloor(J-mk)/(m-9)\right\rfloor\right).
$$
The $k$ exterior pivots pay at least $m$ each by Bézout. At least
$m-9$ internal pivots are outside the smooth set of the other curve,
paying at least $a$ each by the same argument.

Use $p=18+10\lambda+\nu$ in the first case and $p=18+10\lambda$ in the
second. In the first case set $\mu=T_A=0$. In the second subtract
$\mu K$ on the right, for $0\le\mu\le1$. The secondary cost is bounded by
$$
 F_A=w_A-pj_A+\lambda c_A-\mu T_A .
$$
Reserve an upper bound on $(1-\mu)w_C-(p+4\mu)j_C$ on the primary
curve. Only one primary curve is removed from the fixed incidence matrix.
The [price proof](orchard_blend_cost.lean) checks nonnegative linear
combinations of the rate, excess, coverage, chain, exterior-end and
pure bounds. The [summation](orchard_blend_bill.lean) derives a bill
from the signed counts. The independently computed [vertices](audit_192.py)
optimize the four variables directly, including negative values of
the signed expression.

For a block with upper size $N$ and lower removed size $u$ the
[incidence theorem](orchard_incidence.lean) gives a common real
$t\ge0$ with
$$
 \sum_A\frac{(a_A-t)_+^2}{a_A-9}\le
 N-u-\frac{(t-h)^2}{\ell},
 \qquad
 (h,\ell)=
 \begin{cases}(0,9)&u=0,\\ (9,9(u-9)/u)&u>0.\end{cases}
$$
This is the [removal lemma](orchard_reserve.lean), with the family
size bounded above by $N$ in the point coordinate. Use $D_*>0$ for
the residual demand and $V_a$ for the individual secondary bound.
Where $V_a>0$ require $t<a$ and
$$
 V_a(a-9)\left(N-u-\frac{(t-h)^2}{\ell}\right)<D_*(a-t)^2.
$$
Summing gives a contradiction. The [intervals](blend_192.csv) use
thousandths for both endpoints and both prices. The second price
is $\nu$ in an unremoved block and $\mu$ otherwise. The [closed-interval
checks](orchard_blend_check.lean) include the minimum of each quadratic,
the join of each pair of intervals and the last possible fixed point.

## Adjacency on the exterior pencils

From $m=125$ take a system with actual bill at most $J-82D$. Use
the **original** paths, without joins. At an internal pivot give a
pure internal column to a long $C$ path whenever possible. Let $j$
count these paths including unused ones and $v$ count the missing
directions of $L$. Let $u$ count the whole contacts of
[the two-ray argument](contacts.md). In particular $L\le u+3v$.

On the support of an exterior pivot $p$, each heavy vertex has
two adjacent edges. This makes $B$ incidences in all. Let $x$ face
another heavy vertex or an exceptional vertex, $y$ face a light
vertex, and $z_0$ face a pure exterior vertex. Hence $z_0\le O$.

Consider a mixed column with supports $p,q,r$. In a given direction
on $p$, inspect the ray on $q$ bounding the sector next to that
direction. If the path assigned at $q$ uses this ray, its neighbor
on the ray is an interior G vertex. The sector is triangular.
Its third vertex is the next vertex on $p$ in the specified direction.
It is regular by adjacency to G. Its third support, distinct from
$p$ and the triangle side, is a first row of the path at $q$ by the
[shifted triples on the strip](five-cover.md#the-fifth-column).
The two directions on $p$ use opposite rays of $q$ and see different
first rows. For the same direction on $p$, the tests on $q,r$ access
opposite sides of the edge. When both rays are used their first rows
at the far vertex are distinct. A missing ray can always be charged
one demand. For an uncovered column charge both rays if necessary.

* Facing another heavy vertex, both tests at the heavy end require
  an internal first row or a missing ray. Facing an exceptional
  vertex both rays must be missing.
* Along a heavy-light edge at least one of the tests at the heavy
  end requires this payment since the other vertex has an internal
  partner. At the light end take the test on its **other exterior**
  support, which also faces an internal first row or a missing ray.
* Discard the incidence at a pure exterior neighbor.

Let $p_A,p_B$ count the demands at internal heavy and exterior light
columns respectively. We have
$$
 p_A\ge 2x+y,\qquad p_B\ge y,\qquad x+y+z_0=B .
$$
In particular $p_A\ge B-O$ and $p_A+p_B\ge2(B-O)$. No slot is
requested twice. A heavy column at an internal pivot has just one
exterior support, and a light one at an exterior pivot has just one
other exterior support. At each such column its two directions along
that support correspond to different rays.

### Cost of the demands

At a path of the five-column cover let $h$ be the number of demands
on $t$ chosen columns and $i$ the number of internal first rows.
The bound is $\min(t,2)$ if $i=0$, $t+\min(t,2)$ if $i=1$ and $2t$
if $i=2$, since only the two ends can miss a ray.

At an internal pivot on a path foreign to $C$, let $t$ count assigned
heavy columns and $r$ assigned missing pure internal directions.
Bézout gives $t+r+i\le8$. The pivot, both first rows and all central
partners are on the covering cubic, with the first rows disjoint
from the central partners even at ends. Count $9/8$ per heavy column
and $9/10$ per missing pure direction. The surplus $a$ on this path
is at least $9-9t/8-9r/10$. An uncovered heavy column leaves $7/8$,
as both partners are uncovered. A five-column path on $C$ pays for
at most ten missing directions. Uncovered pure partners also suffice.
At exterior pivots take the base cost of one per internal partner.
If $s$ internal partners are assigned to a path including $t$ light
columns, then $t\le s$ and $s+i\le9$. The surplus is $9-s$.
An uncovered light column leaves one.

Let $a,b$ now denote the two total surpluses, measured in cover units.
The [local and summed comparisons](orchard_rays.lean) give simultaneously
$$
 a\ge \tfrac3{10}p_A-\tfrac9{40}B,\qquad
 b\ge \tfrac3{10}p_B-\tfrac{11}{35}l,
$$
$$
 a\ge \tfrac9{58}p_A-\tfrac9{232}B,\qquad
 b\ge \tfrac9{74}p_B-\tfrac1{37}(B+l).
$$
Use the joint demand bound in the first pair and both demand bounds in
the second. Put $A=U-f\ge0$, $B_0=k(k-1)$. Since $B\ge A+O$,
$l\le B_0-O$, these inequalities imply
$$
 G=\max(150A-126B_0,\ 84A-11B_0)\le 400(a+b)+25O .
$$
The internal defective directions cost $g+z$ and the exterior base
cost is $mk$. Thus
$$
 mk+g+z+9j+9B/8+9v/10+a+b\le J-82D .
$$
Set $P=8J+f-8mk-9U$. Eliminating the surpluses gives
$$
 5(720j+72v+85R+85O+6570D)+G\le50P .
$$
This explains the fortieths in the Lean ledger.

## One cutoff for the remaining translations

Use [the uniform argument](uniform.md) when $m\ge161$ and
$64(k+4)\le15(m-4)$, leaving at most 168 internal points. The
zero-hole test $a(n-a)-(n-a)^2-9a-3(n-a)+13>0$ for $110\le a\le168$
again gives the single-orbit limit 109.

For $t\le W$ write
$$
 C(t)=150P-3G-\max(850t,\ 1275t-1275f).
$$
Then $10800j+1080v+850(W-t)\le C(t)$, since $R\le2f$.
Set $d_0=99(m-99)-1$ and take
$t=\max(0,d_0+1-m-U+f)$ if $m\ge148$ and $k\le45$, zero otherwise.
For $t\le W$ we would have
$$
 j\le\lfloor C(t)/10800\rfloor,\qquad
 360(u-30j)\ge360(K-t)-C(t).
$$
Use [the support tables at 204](threshold-204.md#the-support-bound-from-128)
at $a=\max(128,m)$, with the ordinary allowance
$3\lfloor a/2\rfloor(\lfloor a/2\rfloor-33)+270$ throughout. For
$125\le m<128$ enlarge the ordinary size to 128 in the upper bounds.
Every complete pair still has order at most 64 and the nonpair
bounds only increase under padding. Use the three rows for no pair,
order through 55 and order above 55 throughout, without a special
order-64 case. The [class comparison](orchard_contact_classes.lean)
gives the opposite bound $360(u-30j)<360(K-t)-C(t)$.

Thus $W<t$ and only positive $t$ can remain. The ordered completion
failure count satisfies $d\le m+U-f+W\le d_0$, and
$g\le g_0=\min(E,\lfloor(2(d_0-m-U)+E)/3\rfloor)$.
Use $M=m-100$. The [off-diagonal tests](threshold-237.md#removing-just-the-diagonals-that-occur)
on a translation of loss $x$ and overlap $y=m-x$ require
$xy\le d_0$ and $(x-2k-2)y\le g_0$. The [scan](orchard_hundred.lean)
excludes every $M<x<m-8$ directly. Since $2M<m-8$ the low
translations form a subgroup. For the retained coset use
[the reinsertion proof](threshold-237.md#reinsertion), with
$7(m-8-\lfloor d_0/m\rfloor-k-1)>g_0$ and
$d_0<(m-6)(m-12)$. The [endpoint check](orchard_hundred_gap.lean)
handles up to six outliers and every hole count allowed by the energy
bound. This ends the large-curve case.

## Local checks

Run `python -B triples/verify_192.py` from the research directory.
The [generator](blend_data.py) compares its output to the committed
Lean data and the price CSV. The [independent check](audit_192.py)
uses all 2,382 pairs $(n,m)$ with $0\le m\le n$. The 24 blocks have
80 intervals and 2,710 distinct positive quadratic comparisons.
The [per-size report](every-blend-n.csv) counts the comparisons again
for each applicable $n$, giving 10,242. There are 475 support cases,
144 translation cases, 13,104 individual losses and 76,172 hole counts.
The least independent support margin is $569/20$ at $n=193$.
The allocation and incidence checks are conditional on the stated
real geometry.
