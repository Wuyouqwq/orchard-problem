# Displacements in a pencil through an exterior point

This note gives two different tests for a large subset of an integral
real plane cubic. The first requires a finite coset closed under
taking the third point on a line. The second requires only smooth
points. Both tests assume the [real group law](cubic.md). The
geometric inputs are supplied here as mathematical arguments. The
Lean modules below verify the algebraic and counting implications
from explicit hypotheses.

Write $C$ for the cubic, $G$ for its smooth locus and $\kappa$ for
the collinear sum, with tangencies counted with multiplicity.
If $X$ is off $C$, a **mark** is a line through $X$ containing two
specified distinct smooth points. The third intersection is real,
possibly one of the two points. It is smooth since a singular point
would contribute at least two further intersections. In the
applications the line contains exactly three originals including
$X$. A singular original cannot serve as $X$ and gets zero marks.

## The residual relation

On the smooth complex normalization $D$ of $C$, projection from $X$
gives a morphism $f$ of degree three to the pencil. In $D\times D$
take the divisor of $f(p)=f(q)$ and subtract the diagonal once. Call
the resulting reduced curve $\Gamma$. A generic fibre is simple, so
the diagonal has multiplicity one, the residual divisor is generically
reduced, and both residual projections have degree two. For points
in the smooth group this is the relation of two slots in the same
three-root fibre. Slots can coincide at a repeated root. In
particular the relation is symmetric under permutations of
$$ (p,q,\kappa-p-q). $$

We will use the following fact whenever there is at least one mark.
For a real translation by $(a,b)$, there are at most six starting
pairs $(p,q)$ of smooth points such that both
$(p,q)$ and $(p+a,q+b)$ belong to $\Gamma$, unless
$$ a=b,\qquad 3a=0. \tag{1} $$
Here and below the bound counts ordered pairs. A mark gives a simple
real fibre nearby if it is itself a tangent. At a simple double
root the two real branches occur on one side, with the other simple
root persisting. The same observation applies on the normalization.

First suppose $\Gamma$ is irreducible over $\mathbb C$. Translations
extend to $D$, including the rational cases. If the two curves
coincide, use their real points in the group. A vertical period
$(0,b)$ must vanish. In a simple fibre $x,y,z$, the translate
$y+b$ must lie both in $\{y,z\}$ and in $\{y,x\}$. Under the
permutations of the slots, a period $(a,b)$ gives periods $(b,a)$
and $(a,-a-b)$. Subtract and use the vertical observation also after
interchanging the entries. This gives (1). The argument is
[formalized](orchard_pencil_shift.lean) as
**OrchardPencil.stabilizer**.

For two distinct irreducible curves count intersections over the
complex numbers with multiplicity. Here is the degree calculation.
The equality of the two pencil coordinates gives a divisor from
the tensor product of two degree-three bundles, one from each
factor. On $\Gamma$ its translated equation has degree
$3\cdot2+3\cdot2=12$ by the degrees of the projections. Subtract
the translated diagonal contribution. On a smooth cubic the
diagonal and any translate of it have intersection number zero
with each other, since distinct translates are disjoint and the
normal bundle of the diagonal is the trivial tangent bundle.
The diagonal contribution on $\Gamma$ is thus $3+3-0=6$.
This leaves six. These calculations use additivity of
[degrees on curves](https://stacks.math.columbia.edu/tag/0AYQ)
and restriction of divisors on a smooth surface.

For rational normalization $\Gamma$ has bidegree $(2,2)$, giving
eight intersections. At a node its two ordered pairs of distinct
preimages belong to $\Gamma$ and are fixed by every translation,
since the multiplicative translations fix both punctures. This
also holds for a conjugate pair of punctures. At a cusp, the sole
puncture is a ramification point of $f$, since the parametrization
has zero derivative there. Its diagonal pair belongs to $\Gamma$.
Both translations in additive coordinates fix the puncture with
derivative one. Thus the two local equations at this pair have
dependent linear parts and the intersection multiplicity is at
least two. In each case at most six intersections remain in the
smooth group. The [symbolic test](audit_pencil.py) also checks a
rational model by eliminating one parameter. It verifies the
double factor at a cusp without dividing by the discriminant of
the node.

If $\Gamma$ is reducible, no component is constant in either
projection. Both components must have degrees $(1,1)$ and so are
graphs of automorphisms over the pencil. On a generic fibre they
are the two fixed-point-free permutations of three slots, hence
inverse automorphisms of order three. They are real. Indeed, complex
conjugation cannot exchange the graphs at a simple all-real fibre,
where their two values at the same point differ. On a compact smooth
real group they preserve each component and its orientation by
order three. In a small interval all three entries of an orbit then
move in the same group direction, contradicting constant sum.
This includes the solitary node. In the cuspidal case the
ramified real puncture would be a real fixed point of a nontrivial
real order-three projectivity on the projective line. Such a map
preserves orientation, and an increasing map of an interval of
finite order is the identity.

For a real split node the two punctures $0,\infty$ lie in the same
fibre. They are in a three-cycle $0,\infty,z$ with $z$ smooth,
after choosing one of the two automorphisms. Independent
multiplications on the two axes cannot carry its graph to the
other graph, since the image of zero is still infinity. If they
preserve the graph, evaluation at infinity first forces the second
multiplier to be one. Injectivity then forces the first to be
one as well. The inverse graph has the same property by swapping.
Thus outside (1) there is no common component, and the preceding
intersection calculation on the rational product still applies.

## A finite closed grid

Let $P$ be a coset of a finite subgroup with $h$ elements satisfying
$\kappa-P-P=P$. On each occupied circle it consists of $N$ equally
spaced sites, with $N=h$ or $h/2$. A noncompact smooth real group
has finite subgroups of order at most two and is irrelevant when
$3t\le h$, $t\ge2$. Use grid units for lengths, with the orientations
related by translation. For one exterior $X$ mark its exact triples
with two originals from $P$. All three cubic roots are grid sites
at each mark. Let $T_X$ count these lines.

By [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B)
the projection has total ramification at most six. A real simple
ramification separates one and three real roots. At a triple
ramification the nearby fibres on both sides have one real root,
by the local degree-three map. Thus there are at most three
intervals with three distinct real roots, including their limiting
simple tangencies for the marks. In the unbranched all-real case
cut once at an unmarked direction. On the compact singular model
the two punctures are nonreal, so there is no real puncture to
cross.

The three roots trace disjoint open paths on these intervals.
Choose the direction on each interval so that two of the roots
increase in the group order and one decreases. All are strictly
monotone, and the signs follow from constant group sum. At a
tangency the two merging roots have opposite signs, as is seen in
a local coordinate on the normalization. The two increasing roots
are therefore distinct even at a marked endpoint. In a gap between
consecutive marks the three displacements are
$$ (a,b,-a-b),\qquad a,b\in\mathbb Z_{>0}. $$
Write $j=a+b$. For $j<t$ a gap yields two readings by ordering
the increasing roots. For a specified split of $j$, (1) cannot
hold. The only possible nontrivial common period needs both
positive increments at least $N/3$, whereas
$j<t\le h/3\le 2N/3$. The two readings give distinct starting
pairs, and that pair determines its direction and the following
gap in the chosen order. Thus at most $3(j-1)$ gaps cost $j$.
The [code bound](orchard_pencil_shift.lean) only uses an injection
into the ordered splits and six intersection indices.

Let $r\le3$ be the number of intervals with marks, and $L$ the
list of gap costs. Then $T_X=|L|+r$. From the first through the
last mark of each interval the three paths occupy $2\sum j+3r$
grid sites with multiplicity, endpoints included. Different
directions cannot use the same site, and an interval loses at
most two sites to coincidences at tangent endpoints. A singleton
interval loses at most one. Hence
$$ 2\sum_{j\in L} j+r\le h. $$
An interval in a single occupied component stays there throughout.
For the unbranched cut no endpoint at the cut was marked. Replacing
each cost less than $t$ by $t$ needs at most
$3\sum_{j=2}^{t-1}(j-1)(t-j)=t(t-1)(t-2)/2$ more units. We obtain
$$
 2tT_X\le h+(2t-1)r+t(t-1)(t-2)
 \le h+6t-3+t(t-1)(t-2). \tag{2}
$$
Dropping the endpoint saving of three gives the inequality used
in the large-cubic and long-progression tests.

## Rounded cut and actual sizes

Take all $u$ originals in this coset and put $k=n-u$. Each of
the $k$ outsiders contributes zero marks if it is on $C$, by
closure or singularity. In a hypothetical violation there are at
most $n-4$ defective pairs. Counting cross pairs, exact triples
with two outsiders use at most $k(k-1)$ such pairs. Thus
$$ k(u-k+1)-(u+k-4)\le 2\sum_X T_X. \tag{3} $$
When $2\le k\le u/2$, put $z=\lfloor(u-3)/4\rfloor$. The left
side strictly exceeds $2kz$. Indeed if $u=2k$ use $4z\le u-4$.
Otherwise use $4z\le u-3$ and $(k-2)(u-2k-1)\ge0$.

For an integer $t\ge2$ with $3t\le h$, a sufficient condition
for exclusion is consequently
$$
 h\le 2t(z+1)-6t+2-t(t-1)(t-2). \tag{4}
$$
Apply (2) **before** summing over outsiders. Each integer $T_X$
is at most $z$, contradicting (3). The
[rounded argument](orchard_pencil_grid.lean) proves in particular
that $u\ge63$ and $4h\le5u$ suffice with $t=4$.
The earlier [unrounded test](orchard_pencil_bound.lean) also
works for some $k>u/2$.

| Total $n$ | Originals $u$ in a closed coset | Outsiders $k$ | $t$ | Largest $h$ in (4) | Per outsider at most | Required in total at least |
|---:|---:|---:|---:|---:|---:|---:|
| 96 | 64 | 32 | 4 | 82 | 15 | 482 |
| 120 | 80 | 40 | 4 | 114 | 19 | 762 |
| 150 | 100 | 50 | 5 | 162 | 24 | 1202 |
| 179 | 120 | 59 | 5 | 212 | 29 | 1742 |

The examples use the weaker uniform $n-4$ allowance in (3).
For instance at 179 the most that 59 outsiders can contribute
is 1711. The hypothesis specifies 120 members of a single closed
coset. Merely having 120 points on an integral cubic gives no
such conclusion by this argument.

## A separate estimate without a grid

This section is optional for the finite interval. Take **all**
$m$ smooth originals on one integral cubic, forming $A$, with
$k=n-m$ others and $1\le k<m$. Call an ordered pair $(p,q)$ in
$A$ mixed if it is on an exact triple with an exterior original.
Write $H$ for the symmetric zero-one matrix of these pairs, $h_i$
for row sums and $B=\sum_i h_i$. Let $g_i$ count internal
defective partners and $s_i=m-1-h_i-g_i$ the remaining internal
partners. We have $h_i\le k$, $\sum g_i\le2(n-4)$, and (3) with
$m$ in place of $u$ gives $B\ge(k-1)(m-1-k)+3$.

Use the mass
$$ W=\sum_{p,q\in A}H_{pq}s_p s_q. $$
A unit of mass has an exterior point $X$, an ordered mixed pair
$p,q$, and two independently chosen partners $a,b$ on pure
internal triples at $p,q$ respectively. Thus
$$ x=\kappa-a-p,\qquad y=\kappa-b-q $$
both lie in $A$. For fixed $X,a,b$ these are marks on the
reflected ordered relation. The construction takes place on its
normalization, counting each marked pair once. At an ordered pair
of distinct smooth points in the same fibre there is no ambiguity
of branches, since at most one is ramified in a degree-three fibre.

Here are the cuts used for this count. Each coordinate projection
of the normalized residual curve has at most six real critical
points in total. Indeed a critical point of the first projection
requires a ramified second slot of $f$. At a double root only the
pair with the other simple root first contributes to this count.
The diagonal pair is locally the graph exchanging the two roots.
At a triple root a local power coordinate gives two residual
branches with both projections unramified. The same argument
applies with the coordinates exchanged, and is valid on rational
normalization too. Thus there are at most twelve cuts for
critical points.

On compact components cut the first coordinate into thirds on each
circle, choosing the cuts to avoid marks. At most twelve additional
points on the relation are needed, by degree two. On a noncompact
smooth group instead cut at all preimages in either coordinate of
the at most two real punctures, at most eight points. No uncut
real circle component can remain. Indeed a nonconstant coordinate
without a critical point would cover its whole target circle on
the real normalization and meet a cut. This gives at most 24 arcs,
including the case of disconnected normalization. Assign marked
cut points to one side only.

On each arc use the successive rank jumps of $x,y$ in the ordered
originals in their respective group components, with multiplicity
if an arc winds around a circle. Each coordinate is strictly
monotone on a lift. Count grid crossings half-open, including the
destination. For fixed $X,a,b$ the total cost of the jumps is at
most $4m$, since each of the $m$ positions is met at most twice
in each projection. A marked endpoint at a cut is assigned only
once. Each gap costs at least two.

Read each gap of cost $j$ in **both time directions**. Give the
initial $x,y$, the two directions of travel and the positive split
of $j$. These data recover the final $x',y'$ by signed ranks,
including on a circle. They determine the shift of the underlying
ordered pair as $(x-x',y-y')$. On a compact first coordinate
the lift between marks is strictly shorter than a third of a
period. On a line it is nonzero and nontorsion. Thus (1) cannot
interfere. For fixed $X$ at most six underlying initial pairs
remain, each determining $a,b$ and the directed gap. This last
uniqueness uses the fixed subdivision for each $X,a,b$ and
monotonicity of the first coordinate. The
[recovery and code lemmas](orchard_pencil_shift.lean) implement
the algebra of this argument. The resulting cap on gaps of cost
$j$ is $12km^2(j-1)$. Allowing one first mark per arc and
thresholding the gap cost at $t\ge2$ gives the
[spacing inequality](orchard_pencil_rank.lean)
$$
 tW\le km^2\big(24t+4m+2t(t-1)(t-2)\big).
$$

For $d=m-1-k$, the [graph estimate](orchard_pencil_graph.lean)
proves
$$
 \max\{d^2 B,\ dB(m(k-1)-B)/m,\ 3(k-1)(m-2)d^2/8\}
 \le W+2(m-1)k\sum_i g_i.
$$
For example, putting $E=\sum_i h_i^2$ and expanding the two
partner counts on each mixed pair gives the lower bound
$(d^2+2kz)B-2zE$ on the right for $z\le d$. Take $z=0,d$ and
use the zero-one matrix inequality $2mE\le m^2B+B^2$.
One proof of that inequality squares
$m H_{ij}-h_i-h_j+B/m$ and sums over the matrix.
The [combined bound](orchard_pencil_bound.lean) gives an explicit
sufficient region. For $m\ge180$, $10\le k<m$, it suffices to
have $t\ge6$, $t^3\ge m$ and
$$ (m-1-k)^2>18mt^2. $$
With the ceiling cube root this allows a proportion of smooth
points tending to one half from above. This separate asymptotic
statement does not supply the finite closed-grid hypothesis.

## Reproduction

Run `python -B triples/audit_pencil.py` for the rational identities,
gap sums, cut comparisons and numerical examples. Compile the five
modules `orchard_pencil_graph`, `orchard_pencil_rank`,
`orchard_pencil_shift`, `orchard_pencil_bound` and
`orchard_pencil_grid` in [the Lean list](verify_lean.sh).
The endpoint condition, gap readings, real geometry and the cut
from an actual arrangement remain inputs to the formal theorems.
