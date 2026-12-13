# Neighbours and integer labels on one cubic

Fix a real integral cubic $C$ with $m$ smooth originals. Let $L$ count
six times the exact triples of the original arrangement entirely among
these points. A possible singular original stays outside this count.
Assume at least one original is off $C$. We use the smooth group law
with collinear sum $\kappa$ and the projection description recalled
[here](../../docs/descent/oval-review.md#projection-and-the-two-grids).

The input consists of connected pieces of the dual triangular mesh.
Every counted vertex $v$ is G. The three supports through $v$,
written in the primal plane as $a,b,c$, and all six supports of
the surrounding hexagon are distinct smooth originals on $C$.
For a common unsigned step they are
$$
 a,b,c,\quad a\pm h,b\pm h,c\pm h.
$$
Each of the six actual neighbours has the triple obtained by keeping
one entry fixed and adding $h$ to one other and $-h$ to the last.
They are regular, whether or not retained. Each counted vertex has
a G neighbour with the same star description and step. Each piece
contains a triangular face. The directions on any supporting line
include at least four distinct vertices. We count each original
vertex at most once over all pieces on $C$.

Write $j$ for the number of chains in a piece, including singleton
chains. At each vertex take one place on each of its three supports.
Along a retained edge identify the two places on its supporting line.
On a fixed support this graph has no cycle. Indeed the direction of
an off-cubic original at the pivot is an arrangement vertex and
cannot be a retained exact triple on $C$. Hence a piece with $V$
vertices and $E$ retained edges has $j=3V-E$. The perimeter
argument relates these chains to the boundary of the piece. We
will use that one label is constant on a chain. All geometric hypotheses in this
note are inputs to the numerical checks.

## An occupied gap determines the step

We first show that at **each of the three points** in a counted
triple the two step neighbours are its immediate neighbours among
all the smooth originals on its real component, in the natural
group order. This assertion does not depend on how the pieces were
cut out. A cyclic component is given coordinates modulo one. A line
component has real additive coordinates. Orient the components by
translation from the identity component. In either case the maps
$J_a(z)=\kappa-a-z$ are reflections in these coordinates, possibly
between components.

Recall why the projective pencil can be used here. Projection from
$a$ extends at $a$ by the tangent. Two different smooth points
off $a$ give the same direction precisely when they are exchanged
by $J_a$, by the two residual intersections on a line through $a$.
A preserved circle projects to an interval by folding at the two
fixed points. An exchanged circle projects homeomorphically to the
whole pencil. For a singular curve the smooth locus identifies by
projection from the singularity with the real projective line
minus the real tangent directions there. With no removed directions
this is again a circle. Otherwise the components are lines. A
preserved line projects through the quotient by a reflection, an
embedded half-line. An exchanged line projects injectively. These
statements also follow by continuity and injectivity after
factoring by the reflection. The direction to the singularity is
omitted in the noncompact cases. Images of two separately preserved
components are disjoint.

**A step cannot exchange components.** The real group has at most
two components. Take a pivot $a$ for which $b,c$ are on the same
component. Then $J_a$ preserves components. An exchanging step
would give three consecutive directions at $a$ of types $A,B,A$,
where the two disjoint projected intervals are denoted by $A,B$
and $B$ contains the central direction. There is a second occupied
direction of type $B$. Indeed a G neighbour changes at least one
of $b,c$. Its star supplies a point two steps along that family, on
the original component. It is distinct from $a,b,c$ by the same
star, which contains the original three points. Thus $B$ has at
least two occupied directions and the consecutive order $A,B,A$
is impossible on the pencil circle.

If the triple meets both components, projection from either of the
two points on the repeated component exchanges components. For each
partner point, use one of these projections from a different pivot.
Its two shifts and the point itself give three consecutive directions.
The direct arc from the middle point to either shift excludes the
other shift, taking the short representative of $h$ on a circle.
It follows that the open arc is empty of smooth originals, except
possibly the projecting pivot itself. Suppose, for example, that
$c$ occurs strictly between $b$ and $b+h$. Then $c-h$ is strictly
between $b-h$ and $b$, an additional original distinct from the
pivot $c$, which the same pencil excludes. This proves the claim
on both components.

### Three points on one component

On a circle choose the representative $0<h<1/2$. The half-turn is
excluded by the nine distinct points. Put $a,b,c$ in positive cyclic
order and write $x,y,z$ for their three gaps, so $x+y+z=1$.
On a line place the real coordinates in a circle of sufficiently
large circumference so that no arc of length $2h$ used at any of
$a,b,c$ crosses the artificial cut. Rescale to circumference one.
The same arc tests below hold on a line because the direct arcs
involved in membership tests lie in the original real coordinate
interval.

Consider the directions at $a$ represented by $b,b+h$. Their
other representatives are $c,c-h$. Away from the four endpoints,
one side of the two directions in the pencil pulls back to the
symmetric difference
$$
 (b,b+h)\ \triangle\ (c-h,c),
$$
with arcs read positively. To see this, moving on the component
through any one endpoint crosses one of the two directions. These
are four simple crossings by distinctness of both pairs of
representatives. The indicator of the symmetric difference
changes at precisely the same endpoints. The two indicators agree
up to complementation. This also proves the test for a preserved
line, using its ordinary linear order.

The two directions are consecutive in the actual pencil. All three
points $b-h,a+h,a-h$ are other originals with directions different
from those two, by the star. Thus their three indicators are equal.
Define the binary quantities
$$
 f_x=[x<h],\quad g_x=[h<x<2h],\quad
 \bar f_x=f_{1-x},\quad \bar g_x=g_{1-x},
$$
and likewise for $y,z$. No gap or reverse gap equals $h$ or $2h$.
Write $\oplus$ for addition modulo two. Substituting $a+h,a-h,b-h$
respectively, then using the edge $b,b-h$ with the sign reversed,
gives
$$
 \begin{aligned}
 f_x\oplus\bar g_z&=\bar g_x\oplus f_z=\bar f_y,\\
 g_x\oplus\bar f_z&=\bar f_x\oplus g_z=f_y.
 \end{aligned}
$$
For instance $a+h$ lies in the first positive arc exactly for
$x<h$ and in the second exactly for $h<1-z<2h$. Rotating the
three pivots now gives,
for every permutation $(i,j,k)$ of the three gaps,
$$f_i\oplus\bar f_j=g_k=\bar g_k.$$
In particular $f_i\oplus\bar f_i$ is constant. If it were one, at
each gap one of the forward and reverse gaps would be below $h$.
Since $g_i=\bar g_i$, both would be zero. The equations would
make the three binary values $f_i$ pairwise different. Hence the
constant is zero. As $2h<1$, all $f,\bar f$ must be zero, and
so must all $g,\bar g$.

In particular each gap exceeds $2h$. The two arcs in the symmetric
difference are now disjoint and $b-h$ is outside them. The arc
on their side in the pencil contains no occupied direction. Neither
arc contains $a$, so an extra smooth original in either arc would
give such a direction. The negative edge and the other pivots
give all six empty gaps as claimed.

## Actual segments and classes

For a fixed positive step $h$ join consecutive smooth originals on
the same real component exactly at gaps of length $h$. Call the
components of this graph **segments**, allowing a **circle** when
the entire component is equally spaced. A segment which is a path
is numbered from zero in positive order, including its two ends.
The preceding proof shows that every counted original in a star
centre is interior to its segment at that step. Here and below every
position on a circle is interior.

An interior point at one step cannot even be an end of a nontrivial
segment at a different step. Its two actual adjacent gaps both have
the first length. An end needs at least one actual gap of its own
length. Two ends of different steps may agree, which is why the
argument below always keeps one interior point fixed.

A circle of $N$ positions has step $1/N$ and occupies all the smooth
originals of its component. Every noncircular segment of this step
has length at most $N$, **including** the possibility of length
exactly $N$ if another original interrupts the closing gap. The
length count for a collection of distinct segments of one step is
at most $m$.

Group counted vertices by the step and the unordered multiset of
their three segments, together with any sum label specified below.
These labels are constant in a connected piece. On an edge one
member of the triple stays still and the others advance by opposite
steps in their own segments. A passage from a centre to any of its
six neighbours also stays in the same segments, now possibly
reaching endpoints.

At every triangle the three side supports represent the three
segments with multiplicity. For at a vertex the two incident side
supports are two of the entries and the opposite side is one shift
of the remaining entry by the star. On a side support the two
vertices and their two immediate extensions give four distinct
consecutive columns. They have eight distinct partners. All of
these partners are in the corresponding two segments by the
neighbour rule. Thus any participating segment has at least four
positions. If the other two entries come from the same segment,
that segment has at least eight. In fact the three four-position ranges are
pairwise disjoint. For triangle vertices with relative indices
$(0,0,0),(0,1,-1),(1,0,-1)$, they are $[-1,2],[-1,2],[-2,1]$
in the respective families. Each pair occurs as the eight partners
over one of the three sides. This proves that at least 12 positions
are used in all.

## Integer labels away from a pair of circles

In each of the following five models we attach a triple of integer
labels to each counted vertex. After a fixed change of coordinates
separately in each set of labels we have positions $(x,y,z)$ in
an affine integer plane $x+y+z=\text{constant}$. Along the six
incident mesh edges the positions change by the six permutations
of $(0,1,-1)$, with the unchanged coordinate belonging to the
support of that edge. This includes the edges out to the six actual
neighbours, even when not retained. In particular a chain has a
single label.

A class consists of all pieces with the same step, multiset of
segments and any specified sum. Its positions are distinct. The
same holds for the enlarged set obtained by adjoining the six
neighbours of every counted vertex, taking the union when two
vertices use the same neighbour. The label descriptions below
explain both assertions.

1. **Only noncircular segments** ($\mathtt{rank}$). Concatenate the
   distinct participating segments once each in a fixed order.
   Write the three ranks in increasing order as $i,j',k$. Their
   literal integer sum is a class label. The three entries are
   interior, and successive gaps are at least three. Within a
   segment this follows from the nine distinct star points.
   Between segments it follows from the two unused endpoints.
   An elementary move preserves the order and the sum, even after
   one gap drops to one. Use the ranks themselves as the coordinates.
   For a larger size bound one may append positions at the end of
   the line.

2. **One circle alone** ($\mathtt{circle}$). Number the circle
   modulo $N$ and keep the sum $\sigma$ of the three indices
   modulo $N$, represented in $[0,N-1]$. At an entry $p$ let $d_p$
   be its outgoing gap minus its incoming gap in cyclic order.
   Give it colour $(3p+d_p-\sigma)/N\bmod 3$. Across an outgoing
   gap $a$ ending at $q$ we have $3a=N+d_p-d_q$. Thus the colours
   advance by one. Read the gaps $a,b,c$ starting at colour zero.
   The labels in colour order are
   $a-c,b-a,c-b$, with $a-c\equiv\sigma\bmod3$ and all gaps at
   least three. Each label $d$ and its colour $i$ determine its
   point by $3p\equiv\sigma+Ni-d\bmod 3N$. For coordinates subtract
   the fixed residues of the three labels modulo three and divide
   by three. A move keeps cyclic order and colours and makes the
   required changes of the coordinates. The same calculation works
   when an enlarged gap list has minimum one.

3. **Repeated circle $Q$ and a noncircular segment $P$**
   ($\mathtt{split}$). Write $N=|Q|$, $l=|P|$ and use coordinates
   $i,q,r$ on $P,Q,Q$ with $i+q+r=\sigma\bmod N$. This residue
   follows from the group law. For $d=(r-q)\bmod N$ in $[1,N-1]$,
   colour $q$ by $(2q+i+d-\sigma)/N\bmod2$. The other entry $r$
   uses $N-d$ and has the other colour. Order them with $q$ first.
   The labels are
   $$i,\quad i+d,\quad i+N-d,\qquad
     1\le i\le l-2,\quad 3\le d\le N-3,\quad i+d\equiv\sigma\bmod2.$$
   They determine $i,d$ and $2q\bmod 2N$. The coordinates
   $i,-(i+d-\sigma)/2,-(i-d-\sigma)/2$ have the asserted changes.
   In one move $d$ changes by at most two without crossing zero
   modulo $N$, so the colouring persists. At total size bound
   $m$ enlarge $N$ to $m-l$ by translating the last label only.

4. **One circle and a repeated noncircular segment**
   ($\mathtt{repeat}$). Write $i<j'$ for the two ranks in the
   segment of length $t$. The gap is at least three, and both
   ranks are interior. The labels are $i+j',i,j'$. Negate the
   first for the affine coordinates. The sum determines the
   point on the circle. Use $t\le\lfloor m/2\rfloor$.

5. **One circle and two different noncircular segments**
   ($\mathtt{separate}$). Order the segments by length $s\le t$,
   breaking ties once. With interior ranks $i,j'$ in that order
   use the same labels and coordinates as in case 4, with no
   comparison required between the ranks. Since $t$ is at most
   the length of the circle, use $s+2t\le m$ and enlarge $t$
   to $\lfloor(m-s)/2\rfloor$.

There are at most two distinct circles since there are at most
two real components. When both circles occur they account for
all smooth originals on the two components. The remaining model
is treated separately below.

### Charging one layer of neighbours

For one of the five models let $S$ be the set of integer positions
of **all** the counted vertices in its class, possibly in several
pieces. Put $J=|X|+|Y|+|Z|$ for the sizes of the three coordinate
projections of $S$. For nonempty $S$ the union of the positions
and all six neighbours has size at least $|S|+J+3$.

Indeed take $e_1=(0,1,-1)$ and its two cyclic rotations $e_2,e_3$.
The sumset of the three two-point sets $\{0,e_i\}$ consists of
zero and precisely the six neighbour displacements. On adding
$\{0,e_1\}$ to $S$ we gain at least one point on each nonempty
line parallel to $e_1$, gaining at least $|X|$. The projection to
the second coordinate now has size at least $|Y|+1$. Thus adding
$\{0,e_2\}$ gains at least this many points. The third projection
has grown twice, giving at least $|Z|+2$ more on the last addition.
This argument needs no convexity, no connectedness and no absence
of holes.

Every position of this enlarged set is an actual exact triple in
the smooth originals. Every such triple still determines its class.
In fact at least one unshifted member is an interior point of its
segment. In any other representation of this same triple, that
member must be in a nontrivial segment, perhaps as an end. By the
actual gap rule the step agrees. The segments for this step are
disjoint even at their ends. The multiset and the sum label, if
present, can now be read off the triple. Within a class its three
members recover the integer labels by the same rules as above.
In particular no two different integer positions can give that
triple. This proves, with $w=6|S|$, the simultaneous comparison
$$\boxed{\displaystyle\sum_{\text{nonempty classes}}(w+6J+18)\le L.}$$
Only the five listed models are summed here.

The three sets of labels have integer sum fixed after the indicated
coordinate changes. The [increasing-chain count](../../docs/descent/whole-triples.md#a-bound-for-the-circular-classes)
therefore gives $2w\le J^2+3$. An allocation of six units on
each candidate row to the three labels, with entry capacity $p$
and total unassigned remainder at most $E$, gives $w\le pJ+E$
by retaining just the rows in $S$. These bounds apply both to all
pieces of the class together and to any one piece. In the latter
case $J\le j$, as each chain keeps one label. For the whole class
$J$ may be strictly smaller than the sum of the chain counts.
The $18$ in the displayed comparison is used once per nonempty
class.

## A lift for two circles

Let the two circles have common size $N$ and write their triple
type as $P,Q,Q$. Each circle consists of one whole grid on a real
component. Hence $m=2N$ and the cubic is smooth with two real
components. The two points in $Q$ are on the oval, by the even
intersection parity of a transverse line with that component.
The four-column argument gives $N\ge8$. No other step can occur,
by the actual gaps. The only other possible triple type is
$P,P,P$, priced as a single circle.

Write $p,q,r$ for the indices in their grids modulo $N$. Choose
an original point $x$ off $C$ and a continuous nonzero homogeneous
lift on the oval. Such a lift exists since the oval is contractible.
Order each pair by $\det(q,r,x)>0$, using the points at the indicated
indices in the determinant. It is nonzero at every counted exact
triple. Let $d$ be the representative of $r-q\bmod N$ in
$[1,N-1]$. At the counted vertices
$$3\le d\le N-3,\qquad u=2q+d\bmod 2N.$$
The point on $P$ is determined by $u\bmod N$ and the group law.

### Order along the three kinds of edges

The ordering persists along each edge of a piece under continuation
of the two partner families. At a fixed oval pivot $q$, the other
oval point $r$ advances by one actual mesh gap. Projection from
$q$ maps the oval homeomorphically onto the pencil using the
tangent at $q$. The arc traversed by $r$ gives the actual pencil
edge. Indeed the complementary arc has other occupied directions
because the whole oval grid projects to vertices, with the tangent direction
at $q$ represented by $J_q(q)$ in the other complete grid.
The open traversed arc contains neither $q$ nor a point projecting
to $qx$. The determinant thus keeps its sign. The same reasoning
applies at $r$.

At the pivot in $P$, move $q,r$ by opposite single mesh intervals.
Their projected secant always passes through the pivot, by the
collinear sum. The two points do not meet, since $d$ changes by
two and its initial and final values are between $3$ and $N-3$.
In particular the moving arc of $q$ does not meet a fixed point of
the projection reflection. Its projection is an embedded arc,
with no other oval grid direction in its interior. Both preimage
arcs are single open gaps. The entire grid supplies at least
$N/2$ directions, so the complementary arc cannot be the pencil
edge. Hence no secant along the motion contains $x$, and again the
sign is constant.

### Counting without a fixed fundamental interval

Along an edge assign integer changes to $q,r$, each zero or a
signed unit. The change of $d$ is their difference without reduction
modulo $N$. The change of $u$ is their sum modulo $2N$ and we
use the actual increment $0,1$ or $-1$. The labels $q,r,u$
modulo $N,N,2N$ respectively are constant on the corresponding
chains.

If some closed walk has nonzero total change, the two changes of
$q,r$ are equal multiples of $N$ by constancy of $d$ after the
walk. All $N$ residues of each and all $2N$ residues of $u$ must
then occur, so $j\ge4N$. At any chain count, and also across all
pieces of this type together, we have
$$w\le3N(N-5)$$
since each unordered pair in $Q$ is used at most once and has
distance at least three.

If $j<4N$, lift the piece by summing the integer changes along
paths from any one starting point, with initial $r=q+d$.
Vanishing around all walks makes this well defined. Thus the
vertices are distinct points of an integer lattice with coordinates
$q,r,u=q+r$. The three sets of coordinate values are intervals of
integers, by connectedness and the single-step rule. Write their
sizes as $a,b,c$ respectively. Each size is at least two by the
triangle in the piece, and $a+b+c\le j$.

For a sum $u$ the number of possible pairs of integer labels is
the height of the convolution of two intervals, clipped by
$3\le r-q\le N-3$. At height at least $k$ the uncut convolution
uses an interval of $a+b+1-2k$ sums when $k\le\min(a,b)$, and none
otherwise. Thus with $S=j-c$ we can charge at most
$\max(0,\min(c,S+1-2k))$ pairs to the $k$th level. There are
$D=N-5$ possible differences and the parity of the difference
is that of $u$. This gives $\lfloor D/2\rfloor$ full levels.
When $D$ is odd there is one additional level, allowed only at
one parity. The intersection of the two intervals of sums is
an interval, so at most
$\lceil\max(0,\min(c,S-D))/2\rceil$ positions on this level
are allowed. Maximise the resulting bound on vertices over
$2\le c\le j-4$ and intersect with $N(N-5)/2$. This is the
function $\mathtt{pair\_profile}$, returning six times the bound.
The last entry holds also above $4N$. This lift uses no global
choice of integer representatives for different pieces.

### Two independent exclusions

If $P,P,P$ occurs, then $3P=\kappa=P+2Q$ modulo the common
grid subgroup. Thus $P-Q$ has order two in the quotient and
$P\cup Q$ is a closed coset. A closed-coset exclusion may then
be applied at size $2N$.

For the second test put $k=n-2N$. At a point $q$ of $Q$, every
other $Q$ point gives a line through the corresponding point of
$P$. These $N-1$ points of $P$ are distinct. Thus at most one
exact triple at $q$ can use another internal point and an exterior
point. Among the $Nk$ cross pairs from $Q$ to the exterior at
most $N$ can be used this way. At most $k(k-1)$ can occur in
triples with two exterior points, by counting exterior pairs.
The rest must be defects. With at most $f$ unordered defects,
a necessary condition is
$$(N-k)(k-1)\le f.$$

## What the integer checks verify

At each size $m$ from 12 through 147 the [price table](fan_labels_costs0.csv)
gives five lists of allowances $E$ for $w\le pJ+E$. Each entry
bounds the indicated model at that size **and every smaller size
down to 12**. The field $\mathtt{tau}$ is zero throughout. Only
centres with the full G star are used. The prices are the integer
column headers. The zero column is an upper bound for $w$ alone.

The [generator and checker](fan_labels_costs.py) assigns six integer
units per row. It verifies every row budget, label load and total
remainder in Python integers. The external flow routine proposes
the allocations. At a higher price the same allocation remains
available. In the rank model reflection suffices to use the lower
half of the possible sums. In the other models the order, run and
parity bounds above specify the tested domains.

The [reverse check](fan_labels_audit.py) reconstructs the candidate
rows and verifies transfers from labels to rows. For ranks it
subtracts $(1,3,5)$, leaving three strictly increasing ranks in
$[0,m-7]$, and uses the upper half of the sums. On the circle it
groups by a different difference of the gaps modulo three,
which is equivalent after relabelling the residues at a fixed
order. Intermediate prices on a straight portion of an allowance
list follow by taking convex combinations of the two endpoint
allocations. This check also tests the binary implications in
the projection argument and the summation of the heights for
two circles at every order $8$ through $73$.

Run both commands from the project root.

```sh
python -B triples/fan_labels_costs.py
python -B triples/fan_labels_audit.py
```

The checks use no candidate point sets or order types. They verify
the integer models, conditional on the real geometry and the given
pieces. Neither command derives the hypotheses from an arrangement.
