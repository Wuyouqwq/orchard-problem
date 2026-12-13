# Sizes of one class and of two classes

Let $m$ count all smooth originals on one integral cubic in a
hypothetical violation at size $n$, and $f=n-4-2[3\mid n]$.
Use the [five models and the two-circle alternative](fan-labels.md)
and [retained pieces at price 12](threshold-80.md). The size of
a class is the sum of the vertex counts of its retained pieces.
The triple sets obtained by adding one ring of neighbours to
different classes are disjoint. Each nonempty class uses at
least $v+J+3$ exact triples with $v$ vertices and $J$ labels.
The class may contain more than one piece.

When both complete circles participate together in a mixed
triple, use the separate bound at the end of this note. The
other cases admit the following calculation.

## Class sizes

For the rest of the note omit the full-pair alternative.
The [capacity calculation](path_bounds.py) uses two upper
bounds $A,S$ on one class and on the sum of any two different
classes, respectively. To obtain $S$ one may first choose any
positive $F$, include $2F-2$ and investigate pairs containing at
least one class of size at least $F$. In the default calculation
$F=\lfloor(\lceil(m-9)^2/8\rceil+4)/2\rfloor+1$.
The following counts are in vertices.

For a path of length $x$, ranks run from 0 to $x-1$, and centres
use only $1,\ldots,x-2$. Three ranks from the same path must be
separated by at least three, as must two ranks from the same path.
Write $T_x(t)$ for the number of eligible strictly increasing
triples of sum $t$ and $D_x(t)$ for the count of eligible pairs.
Use $T(x)=\max_t T_x(t)$. For two distinct paths $A,B$ of lengths
$x,y$, the class $AAB$ uses at most
$$ U_{x,y}(t)=\sum_{i=1}^{y-2} D_x(t-i) $$
vertices of literal sum $t$ in the separate rank coordinates.
Write $U(x,y)$ for the maximum, set to zero if $x<8$ or $y<4$.
For three distinct paths put $a\le b\le c$ equal to the sorted
interior sizes. The bound for $ABC$ is
$D(x,y,z)=ab-\lfloor(a+b-c)_+^2/4\rfloor$ by the
[increasing-chain count](../../docs/descent/whole-triples.md#a-bound-for-the-circular-classes).
All three bounds are nondecreasing in each path length.
Two other counts used below are
$$
 R(x)=(x-4)_+(x-5)_+/2,\qquad B(s)=\lfloor(s-4)_+^2/4\rfloor .
$$
These count or bound eligible pairs in a single path and pairs
from two paths of total length at most $s$ respectively.

In every comparison let $s$ be the number of unused positions
after taking the distinct paths and circles of the first class.
A class of a **different step** has all its centre entries in
these $s$ positions by the occupied-gap argument. Its size is
therefore at most $\lfloor s(s-1)/6\rfloor$. Even for the rest of
its segments it can use only these $s$ positions and the endpoints
of the earlier paths. It needs at least twelve positions. If this
test fails there is no such second class.

### Finite cosets and long paths

If $u$ specified originals are in a coset of order $H\ge4$ closed
under completion, use the
[restoration test](augmented.md#an-inequality-on-the-enlarged-real-configuration).
For some $a$ from $u$ through $\min(H,m)$, writing
$k=n-a,\ r=H-a$, it is necessary that
$$ ak-k^2-9a-3k+13+r(2a-2r-3k-3)\le0 . $$
The coset may contain other originals. Denote this condition by
$\operatorname{possible}(u,H)$.

For a class $AAA$ on a path of length $x$, if the step $h$ has
finite order $H$, then $H\ge x$ and the full coset is closed by
the group law at one triple. Apply $\operatorname{possible}(x,H)$.
If $H\ge3x/2$ or $h$ has infinite order, count ordered failures of
completion within the path. At rank $i$ reflection moves the rank
interval to a translate by $t-i-(x-1)$, where $t$ is the triple sum.
The number lost from the interval is the minimum of $x,H-x$
and the cyclic distance of this translation from zero, by
intersecting two translates of an interval. At infinite order
drop $H-x$ and use ordinary distance. For
$1\le j\le\lfloor x/2\rfloor$, at most $2j-1$ of these distinct
translations have loss below $j$. Each row may spend one loss on
its diagonal and $n-x$ more on exact triples with outsiders.
Every remaining loss is an ordered defect. Thus
$$ 2f\ \ge\ \sum_{j=n-x+2}^{\lfloor x/2\rfloor}(x+1-2j)
    =\left\lfloor(3x-2n-2)_+^2/4\right\rfloor . $$
This bounds the length in the general calculation.
The [actual segment test](segment.md) decreases the single-class
$AAA$ bound further.
Two classes on a common multiset of paths have distinct sums
separated by at least the order of $h$. At infinite order there
cannot be two. On $AAA$ take the least finite order passing
restoration, truncating at $3x$ since the difference of two
rank sums is smaller.

### Classes using a circle

A circle of size $N$ is a complete grid of step $1/N$ on its
real component. A path of this step has size at most $N$, possibly
exactly $N$ when a further original interrupts the closing gap.
Two such paths on one real component have combined length at most
$N+1$, since their internal gaps occupy $(x+y-2)/N$ of the circle
and a positive gap remains. A cubic with a circle and a path
participating in a mixed triple has two real circle components.
The two-component smooth real locus of a singular cubic consists
of noncompact components, so the curve here is smooth. By parity
of the oval the only mixed triple is $PQQ$, with $Q$ on the oval
and $P$ on the pseudoline. A lone circle with a triple is closed.
A circle contributing only $PPP$ has at most the maximum count
over three residues of
$$a,b,c\ge3,\quad a+b+c=N,\quad a-c\equiv r\pmod3,$$
by the colour labels. Use the restoration test and the complete-grid bound below.

For two grids in a mixed triple, initially take the complete grids
extending the segments, whether or not these positions are all
originals. In the quotient by the step subgroup one has
$P+2Q=\kappa$. If $3P=\kappa$, then $P-Q$ has order two and
the union of the grids is a closed coset of size $2N$. Test
$\operatorname{possible}(N+x,2N)$ when the circle has size $N$
and the participating path size $x$. Otherwise no two members of
$P$ can complete in the specified grids, by the group law and
component parity. With $k=n-N-x$ and $u$ specified members of $P$,
the test is $u(u-1-k)\le 2f$, by counting ordered partners at
each member. Here $u=N$ for repeat and $u=x$ for split. The
following comparisons concern the **same step**.

* **Repeat.** The circle is $P$, the path is in $Q$. The single
  bound is $R(x)$. A further $PPP$ requires the closed case.
  Another repeated path or two fresh paths use at most $R(s)$
  or $B(s)$ respectively. A separated pair using the old path
  and a fresh one has the latter in the same grid as the former,
  by subtracting the collinear sums. The bound is therefore
  $(x-2)(\min(s,N-x)-2)_+$.
* **Separate.** The circle is $P$ and two different paths of
  sizes $x\ge y$ are on the oval. The bound is $(x-2)(y-2)$.
  Allow the lone circle, a repeated old path, a repeated fresh
  path, two fresh paths or one old and one fresh path, using
  respectively the circle bound, $R(x)$, $R(s)$, $B(s)$ and
  $(x-2)(s-2)_+$. A second class using exactly the same two
  paths and circle is impossible because there is no further
  rank sum label.
* **Split.** The circle is $Q$, and every unordered pair in $Q$
  needs a defect or one of the other $n-N$ originals as third
  member. Thus $N(2N-n-1)\le2f$. Use
  $C(N,x)=\lceil(x-2)(N-5)/2\rceil$ for the class, by the
  parity condition in the split labels. A second such class
  has a path of size at most $\min(s,N-x)$ by the group law.
  A $PPP$ class wholly in the old path requires the closed case.
  Its possible size is bounded by $T(x)$. Other $PPP$ classes
  use at least one fresh path, so take the maximum of
  $T(s),U(x,s),U(s,x),B(s)$.
* If the first large class is the lone circle, a further repeat
  was counted above even if the repeat is small. A further
  separate class has size at most $B(\min(m-N,N+1))$.
  Two complete grids of this step are already handled in the
  complete-pair alternative if they participate together. There
  cannot be two lone-circle classes of the same step since one
  of the circles would be the oval.

### Comparing classes on paths

Use separate rank coordinates starting at zero on each path.
This just adds a fixed constant to the sum for each multiset.
The calculation checks that the longest path of each large class
is longer than the number of unused positions. Hence a second
class of the same step cannot use a circle, which would have to
contain at least as many positions as that path.

We repeatedly use disjoint intervals of **formal** pair sums.
For example let $AAB$ have sum $t$, $ABC$ have sum $t'$ and
$A,B,C$ have sizes $x,y,z$. The $AB$ pair sums allowing a
completion in $A$ form $[t-x+1,t]$, those for $C$ form
$[t'-z+1,t']$. The intervals are disjoint. Even without an
eligible pair at a common value, the two expressions for the
group completion would give the same point in two distinct
segments. The same argument holds for $AA$ pairs.

* For $AAA$ and $AAA$ on the same path maximise the sum of
  the two $T_x$ counts with the order separation above. For
  $AAA$ and $AAB$, add to $T_x(t)$ the $s-2$ largest $D_x$
  values outside $[t-x+1,t]$, padding by zeros. This is done
  even when $AAA$ is the smaller class. A second class using
  at least two fresh entries needs $s\ge8$ and has size at
  most $\max(R(s),B(s))$. Indeed a fixed pair of fresh
  positions determines its third member.
* For $AAB$ and $BBB$ simply add $U(x,y)+T(y)$. Two $AAB$
  classes use sums separated by at least $\max(x,y)$.
  For $AAB$ and $ABB$ of sums $t,t'$ the formal $AB$ intervals
  are disjoint. Reflecting all ranks if necessary, take
  $t'\ge t+y$. Maximise the applicable two $U$ counts. For
  $AAB$ and $AAC$ with a fresh path $C$, the formal $AA$
  intervals are disjoint, so use the $y+s-4$ largest $D_x$
  counts. For $AAB$ and $ABC$ use the disjoint $AB$ intervals
  above, so $t'\ge t+z$ after reflection. Increase $z$ to $s$
  if needed, increasing $t'$ by the same amount and shifting
  the $C$ ranks. This preserves the inequality and all earlier
  candidates. If $M(t)$ counts interior $AB$ pairs with sum
  strictly below $t$, the $ABC$ allowance is then
  $M(t')-M(t'-s+2)$. The function $\mathtt{aababc}$ obtains
  $M$ by subtracting translated triangles for the upper rank
  restrictions. The remaining fresh-path alternatives use
  $U(y,s),U(s,x),U(s,y),B(s),T(s)$.
* For $ABC$ take $x\le y\le z$ with $a=x-2,b=y-2,c=z-2$.
  Two classes on this same triple of paths have at most
  $ab$ vertices together. Also take the maximum of two counts
  at sums separated by at least $z$, convolving the three
  interior intervals. With one of the paths repeated in the
  second class, use the largest formal-interval bound above
  over permutations of $x,y,z$. Also the first class uses
  one pair between those two paths per vertex, the second
  uses two. Their sum is at most $(D(x,y,z)+bc)/2$.
  A second class on just one old path uses at most $T(z)$.
  With a fresh path and two distinct old paths take the
  smaller of $bc$ and $D(x,y,z)+D(y,z,s)$ for the sum.
  Remaining fresh-path alternatives for the second size have
  bounds $U(z,s),U(s,z),T(s),B(s)$.

The counts in this discussion group classes by their
multisets, so swapping the names of paths does not introduce new
cases. All counts are upper bounds. In particular the calculation
does not require that any candidate row be realised.

## Single split and two complete grids

For a lone closed circle of size $h$, the extra test is
$(n-h)(2h-n)-3h+4+2[3\mid n]\le0$. With $z$ flexes the circle
has $(h^2-3h+2z)/6$ nominal triples. At most $h-z$ tangents can
add exact triples with two circle members, and all remaining
triples consume an exterior pair. Compare with $6T\ge n(n-1)-2f$.

In a split write $Q$ for the complete oval grid of $N$ points
and $P$ for $x$ consecutive originals in the pseudoline grid $P_0$.
In the quotient by the common subgroup,
$P_0=\kappa-2Q$ and $R_0=\kappa-2P_0$. If $R_0=P_0$ apply
$\operatorname{possible}(N+x,2N)$. Otherwise the only nominal
triples in the selection $P\cup Q$ use one point of $P$.
The tangent index on $Q$ maps to twice its index plus a fixed
offset on the other grid, up to sign. For odd $N$ this covers each
position once, and for even $N$ the multiplicities alternate
between zero and two. Consecutivity gives at least $x-1$ tangencies
through $P$. Thus at least
$$D=\binom{L}{2}-3\lfloor(Nx-x+1)/2\rfloor,\qquad L=N+x$$
pairs in the selection have no third selected point.

Let $k'=n-L$ and let $s'$ count exact triples with two selected
points and one of the $k'$ others. Then
$$D+Lk'-k'(k'-1)-f\le3s'. \tag{1}$$
Indeed at least $D-s'$ internal and $Lk'-2s'-k'(k'-1)$ cross
pairs are defective. Each smooth original outside the selection
supplies at most $\lfloor N/2\rfloor$ chords. A chord of $P$ needs
a third point in $R_0$, one of $Q$ needs a point in the disjoint
$P_0$, and a mixed chord already has its other oval intersection
in $Q$ counted with multiplicity.

### Simultaneous occupancy on the two components

Fix an original $X$ off the cubic. Count exact triples through it
using $PP,QQ,PQ$ respectively by $p,q-d,d$. A mixed triple must
be tangent to the oval, since its other oval root belongs to $Q$.
There are at most two such tangents. For example, take as line at
infinity a line through two distinct pseudoline points. It misses
the oval by intersection multiplicity. The oval bounds a strictly
convex disk since every line meets it in at most two points counted
with multiplicity, so only the two extreme supports can contain $X$.
For $X$ at infinity take the parallel supports. Hence
$$ d\le2,\quad 2p+d\le x,\quad 2q-d\le N,\quad q-d\le N-x. $$
For $p=0$ or $q=d$ we get $p+q\le\lfloor(N+2)/2\rfloor$.

Suppose $p>0$. The point $X$ is outside the disk because a line
through an interior point meets the oval twice. The directions
meeting the oval form one closed interval with two limiting
tangencies, by convexity. It occupies one of at most three
[three-root intervals](pencil-grid.md#a-finite-closed-grid).
Let $r$ be the number of other intervals carrying $PP$ marks,
so $1\le r\le2$.

In grid units the three pseudoline roots at each $PP$ mark have
residues $0,0,\rho$ modulo one, with $0<\rho<1$ since $R_0\ne P_0$.
Between successive marks the two outer roots increase and the
middle decreases as in [the path order argument](segment.md#order-of-the-traces).
At least one slot stays at residue zero, so the middle displacement
in absolute value is at least one. Equality forces the two positive
increments to be $\rho,1-\rho$. At most six such gaps occur, over
all intervals by the [translated relation](pencil-grid.md#the-residual-relation).
The unit negative displacement excludes a common three-torsion
shift since $N\ge8$. Each remaining middle displacement passes
a grid point in its open interior. No other mark or gap can use
that point since it has just one direction from $X$. Together the
$PP$ marks and these extra points occupy at least $3p-6-r$ sites.
The $q$ oval directions each use another pseudoline position. Thus
$$3p+q\le N+6+r. \tag{2}$$

If $q>d$, cut the pseudoline at the third root of a $QQ$ mark.
It lies outside $P$ and outside the closed pseudoline interval
traces. The sites of $P$ are consecutive in this cut order.
At each $PP$ mark the middle root is selected or between the
selected roots. The middle tracks stay between the extreme
selected sites since they miss the cut. Including the $d$
mixed marks gives
$$3p+d\le x+6+r. \tag{3}$$

On the oval interval the two merging roots are on the oval.
The increasing roots consist of one pseudoline root and one oval
root. In a gap between oval marks let their positive integer
increments be $a,b$, the other increment being $-(a+b)$.
The two grids have the same scale by translation. The open
tracks use $a-1$ extra pseudoline and $2b+a-2$ extra oval sites.
The combined cost is at least three except for $(a,b)=(1,1)$,
when it is one.

There are at most $3-r$ of these equal gaps. For a proof put
$X=(0:1:0)$ and depress the homogeneous cubic in the second
coordinate, writing
$$F(u,y,v)=y^3-3A(u,v)y+2B(u,v).$$
The binary cubic $B$ is nonzero by irreducibility. At each end
of a marked pseudoline interval a different pair of roots merges.
In an affine pencil chart containing this closed interval, a
double root $y_0$ gives $B=y_0^3$, and the two merging pairs
give opposite signs. This uses the order of the three real roots
in the chart. The pair cannot be the same at both ends because
its traces would occupy the entire pseudoline. Hence each such
interval uses a distinct interior zero of $B$.

For an equal gap on the oval interval the two increasing roots
have equal group speed somewhere in the open gap by the mean
value theorem. This applies to continuous lifts up to a simple
tangency. In an affine chart with pencil variable $t$ the
invariant differential is a fixed multiple of $dt/F_y$. Indeed
$w\times dw=\omega\nabla F(w)$ for a homogeneous lift $w$ gives
this form, independent of the lift and changed by a constant
under a linear change of coordinates. Projection from a fixed
smooth point gives a residual quadratic in $y$ whose two simple
roots have opposite $1/F_y$. Thus every group reflection pulls
$\omega$ back to $-\omega$, first at regular points and then by
continuity. Composing reflections proves translation invariance.
The factor is common to both components. Since
$F_y=3(y^2-A)$, equal signed speeds require two opposite roots
and the third root zero. This uses a further zero of $B$.
The open gaps are disjoint, proving the bound.

Combining both components for $q>d$ gives
$$
 (3p-6-r)+(3q-d)+3(q-1)-2(3-r)\le2N,\qquad
 3p+6q\le 2N+15-r+d.
$$
Add (3) to eliminate $r,d$. The single-split test in (1) uses
$$
 s'\le(n-m)\max\{\lfloor(N+2)/2\rfloor,\lfloor(x+2N+21)/6\rfloor\}
      +(m-L)\lfloor N/2\rfloor .
$$

### The complete pair

For two full circles carrying a mixed triple, use the
[original necessary condition](fan-labels.md#two-independent-exclusions)
$(N-k')(k'-1)\le f$ with $k'=n-2N$. When $2N\le\lfloor(n+3)/2\rfloor$
allow both $PQQ$ and $PPP$ prices. Otherwise the closed-grid bound
excludes $PPP$, since a single such triple would close the union.
Now $x=N$, $q=d$ and $D=\binom N2+N$. Each oval tangent can be
exact at just one exterior original, so $\sum q\le N$. Use (2),
also immediate if $p=0$, in (1) to obtain
$$\binom N2+N+2Nk'-k'(k'-1)-f\le k'(N+8)+2N.$$
For instance $n=76,N=26$ would require $975\le868$.
For surviving nonclosed pairs retain the $PQQ$ price alone.

The [independent class audit](audit_path_bounds.py) uses direct
frequencies of rank subsets, the expanded restoration polynomial
and both orders of disjoint intervals. Its charge test tries
the allowable values of $p,q,d,r$ individually. It checks all
ten rows using class caps at [75 through 79](threshold-75.md).
