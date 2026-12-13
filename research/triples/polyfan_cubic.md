# The cubic of three G vertices

In the dual arrangement call a triple vertex regular. A G vertex
is regular, with six regular neighbors and six triangular sectors.
We use only short arcs on any support, assuming at least fifteen
vertices on every support as in the [local tests](polyfan.md).
A support in the dual plane is an original point in the primal
plane. A regular dual vertex gives a line containing exactly three
originals.

**Claim.** A triangular face with three G vertices specifies twelve
distinct original points on a unique cubic, up to scale. The two
stars at either end of any one of its edges already determine this
cubic. Two such triangles sharing an edge therefore give the same
cubic. If the cubic is reducible over the complex numbers, it
contains a whole row of four originals on a real line and none
of the eight other originals on this line.

## The twelve supports

Let the face be $vwu$ in that order. Use the following names for
the neighbors of $v,w,u$ in cyclic order up to reversal.
$$
\begin{array}{c|cccccc}
v&w&u&x&t&y&z\\
w&v&u&k&m&l&z\\
u&v&w&k&n&l'&x
\end{array}
$$
Here $k$ is the common exterior apex across $wu$. The triangles
through $v,w$ identify the same $z$, and those through $v,u$
identify the same $x$. At $z$ the four neighbors $y,v,w,l$ are
consecutive. Hence $y,z,l$ are on one support by regularity.
Likewise $t,x,l'$ are collinear. At $k$, the neighbors $m,w,u,n$
are consecutive by the triangles through $w,u$, so $m,k,n$ are
collinear as well.

Write a triple $(i,j,k')$ for a vertex on supports $p_i,q_j,r_{k'}$,
so the vertex name $k$ does not denote the third coordinate. Here
is the full incidence table.
$$
\begin{array}{c|rrr@{\qquad}c|rrr}
v&0&0&0&w&0&1&-1\\
u&1&0&-1&k&1&1&-2\\
x&1&-1&0&l'&2&-1&-1\\
t&0&-1&1&n&2&0&-2\\
y&-1&0&1&m&0&2&-2\\
z&-1&1&0&l&-1&2&-1
\end{array}
$$
To see the labels directly, start the three rows at
$p_0=vw,q_0=vu,r_{-1}=wu$. The four consecutive vertices on
these supports are respectively
$$ (t,v,w,m),\qquad(y,v,u,n),\qquad(l,w,u,l'). $$
The opposite rays at $v,w,u$ also give $x,v,z$ on $r_0$,
$z,w,k$ on $q_1$ and $x,u,k$ on $p_1$. The three collinearities
at $z,x,k$ above give $p_{-1},q_{-1},r_{-2}$. Finally use the
edges $ty,ml,nl'$ for $r_1,q_2,p_2$. At every vertex in the
table the three specified supports differ by their incident
rays. For example at $l$ they follow the three sides $lz,lm,lw$
of the two adjoining triangles. The same reasoning applies to
each of the other exterior positions.

The four consecutive vertices on $p_0$ are distinct and regular.
Their eight partner supports are all different since any other
support meets $p_0$ just once. These partners include all the
$q,r$ labels. The argument on $q_0$ gives distinctness of the
$p,r$ labels, and that on $r_{-1}$ gives distinctness of the
$p,q$ labels. Thus there are twelve distinct supports, and all
twelve triples in the table are actual regular vertices. They
are exactly the labels with
$$
 -1\le i,j\le 2,\qquad -2\le k'\le 1,\qquad i+j+k'=0 .
$$

## An elementary cubic pencil

At any one of $v,w,u$, recenter its three indices to zero. The
star uses the nine points with relative indices $-1,0,1$ in each
row. The six neighboring triples have indices the six permutations
of $(-1,0,1)$. Back in the primal plane, form two cubics $A,B$
as products of the three lines from even and odd permutations
respectively. One line from each family shares exactly one label.
All nine intersections are different, so the common zeros of $A,B$
are exactly those nine points, even over the complex numbers.

Every cubic through any eight of them belongs to the pencil
$\lambda A+\mu B$. Indeed order the three lines of $A$ so that
the first two carry all three designated points each. On the first
line the restriction of the cubic is a multiple of the restriction
of $B$, since the ordered three zeros are distinct. Subtract that
multiple and divide by the first line. The quadratic left over
vanishes at all three designated points of the second line, and is
divisible by that line. The remaining linear form vanishes at the
two designated points of the third line, so is its multiple.
This argument allows a zero restriction at any stage.

The two stars at $v,w$ share seven points. Begin with the pencil
at $v$ and impose $q_2$. This point is outside the common zero set,
so it cuts out a unique nonzero cubic up to scale. It is a real
cubic since the coefficients of the system are real. It contains
eight points of the star at $w$, hence also $r_{-2}$. The star
at $u$ now has eight points on the cubic, so $p_2$ is included
as well. By cyclic symmetry each pair of neighboring stars
determines the cubic. In fact the entire pencil argument applies
to an edge without any reference to irreducibility.

## Which original points can be on one line component?

Relabel $r_{k'}$ as $\widetilde r_{k'+1}$. All three rows now use
the indices $-1,0,1,2$ and a triple has index sum one.
Each point of index zero occurs in four triples, each of indices
$-1,1$ in three, each of index two in two.

Any line with at least four of the twelve points contains at
most one member of each displayed triple, because that triple is
on an exact three-point line. A point of index zero is paired
with every position of either other row in some triple. Thus
if our line contains a zero it contains just the four points
of that row. Otherwise two points from different rows are
permitted together only at index pairs
$$ (-1,-1),\quad(1,2),\quad(2,1),\quad(2,2). $$
A mixed set containing index $-1$ has size at most three because
any occupied second row would also have to use $-1$ only, forcing
the same restriction on the first row. If the set uses only
indices one and two there are at most three twos and at most
one one. Thus every line has at most four of the displayed points.

If the cubic splits into three lines, covering twelve distinct
points forces exactly four points on each and none on any two.
All three lines must contain a zero, since the three zero points
cannot share a line of four. The three lines are precisely the
rows. This also rules out repeated factors. If the cubic is a
line and an irreducible conic, the line must hit every triple,
because an irreducible conic cannot contain three collinear points.
At most three points cannot hit all twelve triples. Equality in
the crude bound of four triples per point would require all
three zeros, and these cover some triples twice. Thus four points
are on the line. They must include a zero, since the only
four-point option without a zero uses three twos and one one,
hitting at most nine triples. This proves the row assertion.
No point of that row also lies on the conic, by any triple
through it and the other two points of that triple. Every line
factor obtained in either case contains at least two real points
and hence is real.

## Verification scope

The [label check](polyfan_cubic.py) verifies the abstract row
incidences, the nine intersections, the steps completing the
three stars and the small covering calculation. It works only
on the fixed twelve labels. The geometry assigning supports to
these labels and the polynomial divisibility argument are
mathematical inputs, outside this check.
