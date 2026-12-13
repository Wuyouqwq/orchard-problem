# Keeping five columns in both counts

Use the setup of [the signed prices](threshold-192.md#common-accounts)
in the shorter range $180\le n\le191$. The bound $e\le187$ gives
a line cap of 19. The same conic estimate suffices for the preliminary
pencil exclusions. Use two systems with the original cuts, flags,
pairs and proposals. The cover charges nine per retained path and one
per uncovered ordered partner. The other count pays 18 per retained
path and records six directions per ordinary recognition. Both
statements are about the mean of the two systems.

## Which paths to retain

The original interiors are used for recognition. An original end can
count towards coverage but never supplies a recognized occurrence.
Take paths of length at least **five**, with one exception described
below. The [seed of four rows](five-cover.md#the-fifth-column) is
available by the common good side of the two successive interior edges.
The pivot, ten partners and the two first rows are distinct. For each
column the first rows go through the two triangle apices of an incident
path edge as third supports. Through such an apex the line to the
column is already a triangle side. This proves disjointness even at
the ends. In particular an integral strip has at least 13 smooth
originals. A singular point cannot participate in a collinear triple
of distinct points of an integral cubic.

This observation about first rows also rules out a support with all
G vertices. Take an open path through all of them. At each interior G
the two first rows continue by the adjacent triangles, independently
of flags on the other rows. Neither first row could meet the support
anywhere. The same proof works with just one D vertex placed at an
end. Thus no ambiguity of repeated endpoints or a projective seam is
needed here.

Use the [extensions](overlap.md#extensions-and-their-cost) with
unchanged tests at the two distinct inside neighbors of the ends.
In the [crossing lemma](../../docs/descent/crossing-968.md#crossing-lemma), comparing
a deep pivot and an interior pivot, the latter needs one incident
interior edge. There are four consecutive columns about that edge.
The outer support on the side of the G apex gives the tenth point
by the same hexagon. Thus the comparison still gives equality if
either cubic is integral. Joins and failures of joins use only the
first edge at each end and their four transverse neighbors as
in [the original rule](chains.md#when-two-paths-have-a-common-end).

At a span-three pair without a double keep the
[middle payment in the opposite system](credit.md#a-skipped-path-is-forced).
It skips a path of length three through five in that system, and we
skip it in **both counts of that system**. At length five the endpoints
are two G cuts, two steps from the middle. In half units of the cover,
charge at most $3+2/2=4$ to this path, within $9/2$. Indeed each cut
costs only half a vertex on each adjacent skipped path, or nothing
if a retained path covers it. No short credit points into this
path. Such a credit requires a D within three steps in that direction,
and the separate opposite transfer also ends at D. Coincident cuts
are handled before charging the path. In the recognition account
the transverse singletons pay the two noncentral interior vertices
and the two copies of the middle need six out of nine. The uniqueness
argument there is unchanged. Every other credit on an actual skipped
path uses length at most four, including the strengthened
[rejections](short-payments.md#a-larger-saving-at-an-isolated-g).
No credit needs the payment now committed to a retained fifth column.

## The same integer bounds

For ordinary recognitions use the [five families](labels.md), with
all positive rows at weight six. Every deep test still has two
neighbors each way. Every use of an interior has both first rows.
The four-step distance and the exclusions for coincidences and swaps
therefore hold with no change. Here are the lower-size details.

* For the split model $P,Q,Q$ with $Q$ complete, allow $N\ge10$
  and $l\ge5$. For the same-run model allow a run of length ten.
  In a complete pair allow order ten. The [short check](check_five.py)
  gives rate nine for the new orders ten and eleven at ordinary
  recognition. A split run of length five has only three interior
  ranks. Split each weight equally between the two labels $i+d$
  and $i+N-d$. Each has at most three rows. For a separate run
  of length five split between $j$ and $i+j$ for the same reason.
  These length-five estimates work for whole contacts too.
* In the [folded order](../../docs/descent/oval-review.md#projection-and-the-two-grids)
  five consecutive terms still cannot alternate between disjoint
  component intervals. In the single folded grid at most one
  internal triple can satisfy $N\mid 2r+1$, $1\le r\le N-2$.
  If only one of the three triples is internal, the pieces have
  lengths two and three. Its middle index is then 1 or $N-2$,
  impossible for $N\ge5$. Two displacements of stride two use
  only four columns, and $4h\ne0$. This gives both the
  [three-coset obstruction](labels.md#why-three-distinct-cosets-cannot-have-two-complete-ones-here)
  and the oval and exterior-point argument for a complete pair.
* For two separate incomplete runs $x\le y$ retain the lower
  size **$x+2y+4$**. In one orbit this follows from $x\ge5$.
  Otherwise take the pivot in the longer run as in
  [the interleaving proof](tangent.md#two-separate-incomplete-runs).
  Four successive gaps in the other grid give four consecutive
  positions in the orbit of the longer run. Each position must be
  missing or be the pivot, since the five columns are consecutive.
  If there are only three missing, the pivot lies among these four.
  At least one immediate neighbor in its orbit is then missing.
  Both first rows are present, a contradiction.
* In the [mesh proof](mesh.md) at most three outliers remain.
  Of the two lists of at least five partners one has two consecutive
  nonoutliers, and both meet the main grid. In the folded single-grid
  argument a piece of length four is already impossible for
  alternating signs. With a split of lengths two and three the
  middle of the longer piece is within two mesh steps of an end,
  impossible for $N\ge20$. All excluded directions are excluded
  at ends too.

Consequently the old [mesh vertices](curves_mesh.csv) and short
rates remain upper bounds. New classes of rate at most nine have
nonpositive excess at every price used to form the vertices. The
unmodified classes can be bounded on their own subset of chains.
Every chain, used or unused, is still charged in the signed estimate.
At whole contacts the [two-ray proof and padding](contacts.md) use
the same labels. For a split model enlarged by four the order is
at least 14, and for one repeated run enlarged by two its length
is at least 12. For a complete pair of order ten or eleven the
distance-one comparison gives rate at most 12. In using an active
complete pair, the empty intervals now give three middle points per
grid, hence $m-6$ in place of $m-8$. The bound $2(m-2N)+3$ from
[nonconsecutiveness](joint.md#a-pair-of-full-orbits-restricts-the-other-classes)
does not change.

## Signed counts

Let $H_i$ be the total recognized directions less 18 times the
number of retained original paths and less six per failed join
charged on the specified integral curves. Let $J_i$ be the cover
bill. With $Q=n-2[3\mid n]$, $f=Q-4$, $e=f-D$, the
[ordinary transfers](threshold-207.md#ordinary-transfers) and
[far-edge cover](far-edge.md#numerical-consequences) give
$$
 \overline{H_i}\ge H+\sum_{r\ge4}e_r t_r,\qquad
 \overline{J_i}\le J-82D-\sum_{r\ge4} d_r t_r,
$$
$$
 H=n(n-1)-173Q+1268,\qquad J=82Q-601,\qquad
 e_r=171\binom r2+48r-576,\quad d_4=305,\quad
 d_r=64\binom r2\quad(r\ge5).
$$
In particular the bills now use exactly the same retained paths.
For large curves keep all contributions including reducibles.
For smaller curves make the assignments of
[the two signed payments](threshold-192.md#combining-two-signed-payments).
Use $c$ on all assigned directions or only on the mixed ones. With
$b$ original paths the corresponding mean lower bounds for
$\sum c-9b$, before the rich-line gains, are
$$
 R_0=n(n-1)-J,\qquad R_1=3(mk-f)-J+2f.
$$
Indeed every uncovered defect direction is outside the mixed count,
and the loss $2D$ is covered by the saving $82D$.

For $0\le\lambda\le11/20$ use the
[reducible argument](threshold-192.md#paying-for-reducible-paths-in-the-sum).
There are at most 124 rich points. For off-conic pivots use
$102+178\lambda$ per rich-line incidence. For other reducible
paths the charged line may now have just five originals. The
[local comparison](check_five.py) verifies at both endpoints
$$
 r(102+178\lambda)+191[\,r(4+2\lambda)-18-9\lambda\,]_+[r\ge5]
 \le e_r+\lambda d_r .
$$
Only integral cubics remain. On each of them put $w=\max(0,w_0-6b_0)$
for the raw recognition count and failed joins there, and let $j$
count all chains. Replacing original path counts by chain counts
only increases the left side. Thus
$$
 \sum_A\overline{w_A-(18+9\lambda)j_A+\lambda c_A}
 \ge H+\lambda R_d,\qquad d=0,1 .
$$
Sizes through 24 may be dropped since $9+\lambda(24-12)\le18$.
All geometric inputs remain conditional.
