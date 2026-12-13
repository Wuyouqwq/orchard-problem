# Local charges for triangles with three G vertices

Use the dual projective line arrangement and the conventions of
[the triangle construction](polyfan_cubic.md). All supports have at
least 47 vertices in the present application, by the
[pair count](polyfan_split.md). The following letters refer to vertices.

* X is ordinary (multiplicity two), H has multiplicity at least four.
* A regular vertex has multiplicity three. It is G when all six
  neighbours are regular and all six sectors triangular. Write R for
  a regular vertex which is not G.

A failed sector is a corner of a face with at least four sides. Every
G neighbour forces both sectors incident to its ray to be triangular.
The two adjacent neighbours are then regular. A G star is consequently
a cyclic word of length six in G and R.

## Delete the one-face ears

Glue all triangular faces with three G vertices along their common
edges, taking components by edge adjacency. Split a vertex at the
gaps in its link. A consecutive run of $r\ge2$ G neighbours gives
$r-1$ triangles at a boundary copy of the vertex. With six G
neighbours the vertex is interior. Two nontrivial runs at one G
vertex can only be two runs of length two. A **live** vertex has
at least three consecutive G neighbours. All its incident triangles
in this complex belong to one component. The remaining G vertices
are inactive.

At a boundary vertex with $r=2$ call the unique incident triangle an
ear at that vertex. Set aside components with just one or two faces.
In any other component remove all the original ears simultaneously,
keeping the vertices and edges of the remaining triangles. Each ear
triangle is a leaf in the face adjacency graph, since two of its
edges are exposed. It has only one ear vertex, since otherwise the
component is a single triangle. The third edge is retained, since
two adjacent leaves would form a component with two faces. The
remaining faces are nonempty and connected. A non-ear vertex could
lose all its incident faces only if its fan consisted of two leaves
sharing an edge. In an interior fan each face has two neighbours
within the fan, and in a boundary fan only the end faces can be
leaves. Hence every live vertex in these components remains exactly
once. All split copies have been removed. The surviving links are
circles or intervals since deletions only shorten the ends of a fan.
Call the resulting components **pieces**.

Here are the topological details. A component before deletion has
boundary. Otherwise every vertex in it has its whole neighbourhood
there, so by connectivity of the arrangement all vertices would be
regular. This contradicts Melchior's inequality. The arrangement
is not a pencil since the pair budget forbids a line containing
all originals. Deletion of an ear removes one vertex, two edges
and one face. It preserves $\chi$, the Euler characteristic, and
reduces the number of boundary edges by one. In a connected complex
of this kind $\chi\le1$. Indeed over $\mathbf F_2$ a two-cycle has
equal coefficients on any two adjacent faces and zero coefficient
next to a boundary edge. The triangular boundaries are therefore
independent in the cycle space of the connected graph.

Write $V,E,P$ for the vertex, edge and boundary edge counts of
a piece. Put $j=3V-E$. Counting triangles and their edges gives
$$
 j=P+3\chi,\qquad
 \sum_{\text{boundary before deletion}}(4-r)=6\chi .
$$
The second identity uses degree six at every interior vertex and
degree $r$ at a boundary copy. By the
[chain argument](polyfan_split.md#pieces-and-chains), $j$ counts
the maximal chains on the supports, including singletons.

## Cost of a live vertex

Use a price $11\le p\le24$ and put $u=(p-6)/2$. We want to keep
the following signed quantity on each piece:
$$
 6V-pP+6u\chi=6V-pj+(6p-18)\chi\ \le\ 6V-pj+6p-18. \tag{1}
$$
Start every regular vertex with six units. Charge six at R and at
an inactive G, zero at an interior G, and
$p+u(r-4)$ at a live boundary G. There is one deduction. On a
boundary edge of the original complex with one live end and one
inactive end, deduct $u$ when the live run has length four or five,
and $u/2$ when it has length three.

To see that these charges suffice, take a component with at least
three faces and $d$ ears. Before deduction the sum on its live
boundary is
$$ p(P+d)-6u\chi-6d=pP-6u\chi+2ud. $$
There are at most two deductions per ear. The net charge is at
least $pP-6u\chi$, as needed for (1). In a two-face component
the two live vertices each have $r=3$ and two deductions of $u/2$,
leaving charge $p-2u=6$. A single triangle has only inactive
vertices. The six units at an inactive vertex are charged once
even if it had several copies. Thus $6t_3$ is bounded above by
the net charges plus the sum of the right sides of (1).

## The four local inequalities

Let $q$ count failed sectors at R and X, and put
$y=2\sum_{r\ge4}r t_r$. The total net charge is at most
$$
 X_p t_2+ E_p q+ A_p y. \tag{2}
$$
Interpolate linearly between successive columns in this table.

| Price $p$ | 11 | 12 | 18 | 24 |
|---|---:|---:|---:|---:|
| Ordinary $X_p$ | $-47/4$ | $-27/2$ | $-27$ | $-75/2$ |
| Failed corner $E_p$ | 23 | 24 | $69/2$ | 45 |
| High ray $A_p$ | $61/2$ | 33 | 48 | 63 |

Here is an explicit way to check (2). The
[table of signed prices](fan_local.csv) stores each in units
of $1/120$. At each G, X, R and certain RR edges, multiply the
following entries by their table prices and add. The result must
be at least the charge at that location. Each deduction is
assigned to the unique R apex across its boundary edge. At X and
at the RR edges the required charge is zero. All entries other
than the three displayed ones cancel or contribute a nonpositive
total. The local inequalities are affine in $p$. It therefore
suffices to check the four columns.

At R and X each failed sector adds one E, and each H neighbour adds
one A. There are at most $y$ such rays. Add one X at every ordinary
vertex. Use a cyclic word of neighbours and a bit $f_i$ for failure
between neighbours $i$ and $i+1$. In the remaining instructions
digits in a pair are sorted. An entry described as added at one end
and subtracted at another has the same key and opposite coefficient.

### Flags and G sectors

Call the flag on an edge joining consecutive G neighbours at R
single if the other apex of this GG edge is G, and double otherwise.
The opposite face is triangular and its apex regular. Thus a single
flag describes exactly a boundary edge, and knows both its ends.
At G one reads this flag from the next letter beyond its adjacent G.

Look first at a ray from G to R flanked by G on both sides. Add
one entry of type **m** at G and subtract it at R. Use the two
flags at this ray. Two singles give m11 at a live vertex and m44
at an inactive one. One of each gives m12 or m24 respectively,
and two doubles give m22. In the two-single live case the run has
length five, and in the mixed live case it has length three.

For a pair of consecutive R neighbours of G the RR side of the
triangle receives one entry of type **g** at G. Its digits are the
following marks of the two GR incidences, also visible as marks on
the G rays at the R ends.

| Mark | Case at G |
|---|---|
| 0 | The R has R on both sides and G is inactive |
| 3 | The R has R on both sides and G is live |
| 2 | The other flank has a double flag |
| 4 | The other flank has a single flag and G is inactive |
| 1 | The other flank has a single flag and the run has length three |
| 5 | The other flank has a single flag and the run has length four |

Reading six letters gives exactly g00, g02, g04, g13, g22, g24
and g55. Mark 3 occurs only at the middle R of GGGRRR. At an
m incidence use mark 4 for an inactive single and 1 for a live
single. At an R star allow all these marks compatible with the
incident flags, even if some cannot occur together. A single
with just one end marked 4 receives the deduction. The live end
gets the larger deduction precisely for mark 5 or for two singles
at an m incidence.

### Matching at RR and RX edges

At either end of an RR edge with a G apex, add one **a** entry
describing its sides. Include the bit recording whether this end
has any failure. The G side bears its mark. For a triangular side
with an R or H apex write just R or H. For an ordinary apex write X
with a bit recording failure in the sector just beyond that apex
at this end. For a failed side write Q with the failure bit two
sectors farther on at this end in the same direction. In the
notation $(X,Y,V,L,w_0,D)$ of the
[polygon test](polyfan.md#the-condition-on-the-two-ends) at $W$,
this last bit is for the sector between $w_0,D$.

At the edge subtract both a entries and the g entry for each
common G apex. The types of the sides must agree at the two
ends. Match marks only in the seven allowed pairs. With two G
apices allow either matching. There are two further restrictions
for g55. Both flags would have to be single.

* An X side requires at least one failed sector at **each** end,
  by the [ordinary triangle test](polyfan.md#an-ordinary-apex-opposite-a-g-apex).
* A Q side requires at least one of the two extra bits set,
  by the polygon test.

On an RX edge add one **e** entry at X and subtract it at R,
recording the unordered pair of sides. Write Q for a failed
side and X or H for a triangle with that apex type. For a triangle
with an R apex, look across the RR side. Record R0 for a G
apex there, R1 for a failed face and R2 for another triangle.
These data can be read at R. At X allow all three choices,
using the same choice for the two edges of each such triangle.

Every XX edge has a failed side. Also, at a failure-free X with
no high neighbour the neighbours are all R, and one of each
opposite pair of sides must have mark R1. These are the
[ordinary quadrilateral restrictions](../../docs/descent/one-sided-strips.md#summing-over-the-exceptional-centers).
In particular the latter uses the opposite sides of the four
triangles around X, not sectors of X itself.

### Four one-sided counts

The keys below permit surplus offers. Each occurrence is priced
with the indicated sign.

1. **xb**, price nonpositive. At an ordinary centre add one
   for every triangle between two R neighbours whose two adjacent
   sectors at the centre are failed. At an RR edge with G on
   one side and X1 at both ends on the other, subtract one.
   The two X1 bits concern the same two adjacent faces seen at X.
   Each subtraction has its own triangle.
2. **owe**, price nonnegative. At an ordinary centre with one
   failure and no high neighbour add one per X neighbour.
   At an ordinary centre with at least two failures subtract one
   per X neighbour. By the [adjacent ordinary test](../../docs/descent/ordinary-gaps-858.md#two-local-reserves)
   the neighbour of each claimant must have at least two failures.
3. **cold**, price nonnegative. Add one at an R vertex $w$ in
   order $(V,a,X,b,X',c)$ of types GRXRXR, with mark 3 at $V$
   and its sole failure between $b$ and one of the two X vertices.
   Subtract one at the X end of an eQ-R0 edge if it has more
   than one failure, and of an eR0-R1 edge if it has any failure.
   Also subtract one at an R end of an RR edge with sides G1,X0
   if this end has a failure or a high neighbour.
   To find an offer take the failure at $b,X'$ by symmetry.
   The edges to $X',X$ have keys eQ-R0 and eR0-R1 respectively.
   If neither offers, the two ordinary vertices have just one
   failure in total. Both $a,c$ then see G1,X0 on their edges
   to $w$. The opposite flags are single because the remaining
   three neighbours of $V$ are G. By the
   [cold test](polyfan.md#the-cold-test) at least one of $a,c$
   must offer.
4. **heat**, price nonnegative. Add one at $w$ for each mark
   3 with order $(V,a,d,b,X',c)$, $d$ regular, $X'$ ordinary,
   and triangles $awd,cwX'$, allowing reversal. Subtract one at
   an R end of an RR edge with sides G1,X1. Also subtract one
   for sides G1,R if the sector two steps beyond the R triangle
   at this end, going away from the G side, fails. Indeed in
   the order $(w,V,R,T,U,d)$ at $a$ the latter is the sector
   $TaU$. In the order $(w,V,L,T',U',X')$ at $c$ the X1 bit is
   for $U'cX'$. At least one offer exists by the
   [hot test](polyfan.md#the-hot-test).

An offer for cold specifies $w$ as the other endpoint, and that
star has at most one cold claim. An offer for heat specifies $w$
and the unique G apex $V$ at that edge. No offer is needed twice
for its key. Different keys are separate terms of the same local
inequality.

The [local check](fan_local.py) reads the table and verifies
23,804 integer inequalities after taking cyclic and reflection
representatives. It checks the price signs and the three unit
charges in (2). The [second check](polyfan_local_audit.py) builds
the local cases in all orientations, deriving the g pairs from
the G stars. It uses 245,372 inequalities and does not import the
first generator. The optional optimiser only proposes prices.

## From local charges to an integral-curve demand

For $a_H=\sum_{r\ge4}\binom r2t_r$ and
$b_H=\sum_{r\ge4}(r-3)t_r$, Euler's formula gives
$q\le4(t_2-3-b_H)$. In fact each face of length $d\ge4$
has $d\le4(d-3)$ and the sum of $d-3$ over all faces is
$t_2-3-b_H$. Put $C_p=X_p+4E_p$. The
[reducible calculation](polyfan_split.md) bounds the contribution
of the reducible pieces together with $A_p y$ by
$C_p a_H+4E_p b_H$. Since $e=t_2+a_H\le f$ and
$6t_3=n(n-1)-2e$, the integral pieces alone satisfy
$$
 \sum_{\text{integral pieces}}(6V-pj+6p-18)
 \ \ge\ n(n-1)-(2+C_p)f+12E_p. \tag{3}
$$
This is the local input used in the [incidence calculation](threshold-120.md).
The [Lean proof](orchard_fan_bill.lean) derives (3) in sixteenths
from the aggregate counts. The interpretation of an arrangement
as these counts and the local price verifications above are external.
