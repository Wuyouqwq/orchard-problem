# A large cubic at sizes 96 through 119

Let $A$ be the $m$ smooth originals on any fixed real integral cubic,
$k=n-m\ge1$. A singular original is one of the $k$. The following
lower limits on $m$ suffice for $t_3\le\lfloor n(n-3)/6\rfloor+1$
under the geometric displacement inputs described below.

| $n$ | 96 | 97 | 98 | 99 | 100 | 101 | 102 | 103 | 104 | 105 | 106 | 107 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $m$ | 75 | 77 | 76 | 79 | 78 | 80 | 79 | 82 | 81 | 83 | 82 | 85 |
| $n$ | 108 | 109 | 110 | 111 | 112 | 113 | 114 | 115 | 116 | 117 | 118 | 119 |
| $m$ | 84 | 86 | 85 | 88 | 87 | 89 | 88 | 91 | 90 | 92 | 91 | 93 |

Use the [quarter theorem](quarter.md) when $m\ge4k+14$. This leaves
120 size pairs. There is no maximality assumption and no use of
mesh or component counts.

## Two geometric inputs

Use the abelian group of the smooth locus with collinear sum
$\kappa$. We use the [projection argument](pencil-grid.md) in the
following two forms. Only exterior points **off the cubic** are charged. A singular
original can supply no heavy chord, by the degree of the cubic.

* Suppose $P$ is a finite coset of order $h$, closed under
  completion, and $U$ consists of all original points in $P$.
  Let $B$ count both
  orders of pairs from $U$ on exact triples with a point off the
  cubic. Then
  $$
  tB\le k(h+6t+t(t-1)(t-2)),\qquad t=5,6. \tag{1}
  $$
  Here $|U|\ge74$. Even with two components there are more than 18
  grid positions on each occupied component.
* Suppose $X$ is a complete coset of even order $l\in\{26,28,30\}$
  and $Q=\kappa-X-X$ is a **different** coset of the same subgroup.
  A point off the cubic lies on at most $(l-2)/2$ exact triples
  with two members of $X$.

Here are the geometric facts needed for these counts. In projection
from an exterior point, order the marks on the real arcs with three
real roots. There are at most three such arcs. A full circle
without real branching can be cut at an unmarked direction. The three root paths
have disjoint open traces, with two moving in one group direction
and the other in the opposite direction. Consecutive marks give a
displacement $(u,v,-u-v)$ after choosing the direction and order,
$u,v>0$. Its cost $j=u+v$ is half the total variation of the three
coordinates, in mesh units. For any fixed two positive increments
with the displacement outside the stabilizer, the translated residual
projection relation has at most six intersections with itself.
Equivalently at most six gaps give that unordered pair of distinct
increments, and at most three when they coincide. In the equal case
the two orders already give two different intersections. At a
simple tangent the merging paths have opposite orientations,
so the two increasing coordinates are still distinct. These
facts about projection, the translated relation and its stabilizer
are geometric inputs, not consequences of the arithmetic test.

For (1) the increments are positive integers. Costs below $t$ give
at most $3(j-1)$ gaps of cost $j$, by swapping the two increasing
coordinates. They are too short for a nonzero common three-torsion
displacement. The sum of all costs at one exterior point is at most
$h/2$. Each arc contributes at most one initial mark. Thus replacing
every cost by $t$ requires at most
$3\sum_{j=2}^{t-1}(j-1)(t-j)=t(t-1)(t-2)/2$ extra units. This is
the bound in the [grid calculation](orchard_pencil_rank.lean).

For the second count, let $N$ be the grid size on one occupied
circle. The two marked points in $X$ have residue zero in grid units.
The third root belongs to $Q$ and is distinct, since $Q\ne X$.
If $X$ is on the pseudoline alone then $Q$ is also there, by the
even intersection parity of the oval. This case includes the
one-circle calculation. If $X$ meets both components, use an origin
in $X$ on each component and $N=l/2$. In either case $Q$ has a
fixed residue $\rho\in(0,1)$ on each component where it occurs.
The three paths have total variation at most $l$ in grid units.
Suppose there is a perfect matching, so $2T=l$. Every grid point
of $X$ then projects to a mark. A path between consecutive marks
cannot pass through any point of $X$ in its open interval. In
particular a jump between $X$ and $Q$, in either direction, is
strictly shorter than one grid unit.

Consecutive marks have residue lists permuting $(0,0,\rho)$.
If the positions of the residues agree then $j\ge2$. Otherwise
one coordinate stays in $X$ and the two others switch between
$X$ and $Q$. The jump that stays in $X$ is integral. It cannot
be positive, since then the negative jump would have length greater
than one while switching residues. So the integral jump is the
negative one, and $j<2$ requires $j=1$. The positive steps are
$\rho,1-\rho$. There are at most
six such gaps. The displacement cannot be a common three-torsion
shift, since one step is a full grid unit and $N>3$. Consequently
$2T\le l/2+6+6<l$, excluding a perfect matching. The argument
uses full occupancy only to rule out a perfect matching.

If $X$ lies on the oval alone then $Q$ is on the pseudoline.
The root components determine their residues throughout each arc,
so all jumps are integral in units of $1/l$. The total variation
is at most $2l$ and only cost two can save anything at threshold
three. This happens at most three times, giving $3T\le l+3+9$.
Here again $2T<l$. In both cases the asserted even-order bound
follows by integrality. A noncompact component cannot carry such a grid.
No bound of this kind on an exterior point **in** $Q$ is used.

## The initial group

Assume a violation. Set
$$
 f=n-4-2[3\mid n],\quad \epsilon=[2\mid n],\quad
 c=k+1,\quad G=2f-\epsilon k.
$$
At most $f$ unordered pairs are defective, meaning that their line
is not an exact triple. All defect degrees have parity $\epsilon$
by incidence. Thus the **full** degree sum on $A$ is at most $G$.
Let $\pi(x)$ round an integer up to this parity. Write $g_x$ for
the degree within $A$, $R_x(y)=\kappa-x-y$ and
$d_x=|R_x(A)\setminus A|$. Counting the diagonal and using a
matching at each exterior point gives
$$
 d_x\le c+g_x,\qquad \sum_A d_x\le D_*:=cm+G-k[m\text{ odd}].
$$
The [rectangle count](uniform.md#a-direct-injection) bounds each
translation loss $x$ by $(x-2c)(m-x)\le G$. Choose a gap so each
loss is at most $M$ or at least $H$. Put $a=m-M$.
The loss at a difference of originals $x,y\in A$ is at most
$d_x+d_y$, by composing reflections.

Fix a rational $0<R<m-1$ to be chosen below. Let $b$ be largest
with $2b<H$ and $2b^2<R^2$. Form $A_0=\{x:d_x\le b\}$, and put
$d=b+1-c>0$. Bound $m-|A_0|$ by the largest $s_0$ satisfying
$$
 s_0\pi(d)+(m-s_0)\epsilon\le G,\qquad
 2s_0d-s_0(s_0-1)\le G.
$$
The second inequality counts the internal defects of the omitted
rows and their transposes. The computation gives $a>2$ and
$(m-s_0)(m-2s_0)>D_*$.

Let $P$ be the coset generated by $A_0$ and set
$U=A\cap P$, $u=|U|=m-y$, $\ell=k+y$. If $P$ is not closed under
completion, the completions of two members lie in a disjoint coset.
Each retained pivot then has at most $y$ successful partners in $U$,
giving $u(u-y)>D_*$ failures. Thus $P$ is closed. Each smooth
outlier has at most $y$ partners in $U$ completing in $A$, and at
most $k$ others on exact triples. This implies $y(m-2y-k)\le f$,
which rules out $2\le y\le s_0$ by direct calculation.
Translate the origin into $A_0$, changing $\kappa$ accordingly.

## A large character sum

If $P$ is finite of order $h$, use $B$ from (1). The $y$ smooth
outliers supply no such triples, by closure. Counting cross pairs,
bounding the triples using two outsiders by the number of outsider
pairs, and using a matching at each exterior point gives
$$\ell(u-\ell+1)-f\le B\le k(u-[u\text{ odd}]).$$
For the failures restricted to $U$ we have
$$
 D_U=\sum_{x\in U}|R_x(U)\setminus U|\le u+B+G_y,\qquad
 G_y=\min\{2f-\epsilon\ell,\ 2f-2y(m-2y-k)\}.
$$
Put $h_0=\max(5B/k-90,6B/k-156)$, a lower bound on $h$ by (1).
For each $y=0,1$ take the endpoints of the displayed interval for
$B$, also including $66k$ if it lies between them. Check $h_0>u$
and take $R$ to be the minimum of
$$
 u-\frac{(u+B+G_y)h_0}{u(h_0-u)}
$$
over those choices. After clearing the positive denominator the
comparison to $R$ is concave in $B$ on either side of $66k$.
Also $h/(h-u)$ decreases with $h$.

By [character orthogonality](spectrum.md#fourier-bound-after-refilling-the-original-points)
some nontrivial character $\chi$ has $S=\sum_{x\in U}\chi(x)\ne0$
and
$$
 |S|\ge \frac{\operatorname{Re}(\overline{\chi(\kappa)}S^3)}{|S|^2}
 \ge u-\frac{hD_U}{u(h-u)}\ge R.
$$
If $P$ is infinite it is still finitely generated. Choose a surjection
$\lambda:P\to\mathbb Z$. The nontrivial characters
$\exp(2\pi i\lambda(\cdot)/j)$ for $j>1$ give $|S|\to u>R$.
In both cases $\chi$ is nonconstant on $A_0$ since its differences
generate $P$.

For $x\in U$ write
$\psi_x=\arg(\overline{\chi(\kappa)}S^2\chi(x))$ in $(-\pi,\pi]$.
Comparing the sums over $U$ and its reflection gives
$$
 2d_x\ge 2|R_x(U)\setminus U|
 \ge |S-\chi(\kappa-x)\overline S|
 = 2|S|\sin(|\psi_x|/2)\ge 2R\sin(|\psi_x|/2).
$$
Thus $A_0$ lies in the open semicircle $|\psi|<\pi/2$. Retain
**all** of $U$ in the smallest interval of arguments containing
$A_0$, endpoints included. Call this set $I$, put $O=A\setminus I$
and $s=|O|\le s_0$. Translate the arc labels to $[0,L]$,
$0<L<\pi$. Successful ordered triples within $U$ have fixed label
sum modulo $2\pi$, with repeats allowed.

## Exterior points with two neighbours

At the two endpoint fibres take the nonnegative parts of
$\min d_x-c$, in increasing order $p\le q$. Both are at most $d-1$.
Choose a minimizing pivot at each end. Put $t=c+q$,
$\alpha=\arcsin(t/R)<\pi/4$. Both extreme arguments are in
$[-2\alpha,2\alpha]$, so $L\le4\alpha$.

Call a point of $O$ far when $d_x\ge\lceil\sqrt{R^2-t^2}\rceil$,
and let $j$ count these points. For any translation of loss at most
$M$ there are at least $a>2$ represented pairs. Thus the translation
lies in $P$, since at most one point of $A$ is outside $P$.
Consider one whose circular displacement has magnitude at least $L$.
An exterior point with both neighbours in $I$ is then far. Indeed
it is in $U$ and is one of the two circular midpoints of its
neighbours. The midpoint in the argument interval belongs to the
interval, whereas our exterior point does not. Its argument has
magnitude at least $\pi-2\alpha$, as required by the sine bound.
This also holds for a half-turn, with the two neighbours counted
in opposite directions.

For such a translation count represented pairs as directed edges.
At most $s+j$ edges go between $I$ and $O$, since only far points
can have two such incidences. The number meeting $O$ is at most
$(3s+j)/2$ by the degree bound two on $O$. Apply this to the
translation between the chosen pivots. Its loss is at most
$2b<H$, hence at most $M$. All pairs within $I$ for this translation
join the two endpoints. Each endpoint fibre therefore has size
at least
$$v_0=\max(1,\lceil(2a-3s-j)/2\rceil).$$

If $2a>3s+j$, **every** translation of loss at most $M$ has circular
displacement of magnitude at most $L$. For any point of $O$, if either
difference to the two pivots has high loss, its failure count is at
least $H-t$. Otherwise its arc label modulo $2\pi$ must be in
$[2\pi-L,2L]$, since it lies outside $[0,L]$ and has circular
distance at most $L$ to both ends. This requires $L\ge2\pi/3$
and $2t\ge R$. Its argument has magnitude at least
$2\pi-L-2\alpha\ge2\pi-6\alpha$, giving
$d_x\ge R\sin(3\alpha)=3t-4t^3/R^2$.

Consequently every outside row has $d_x\ge c+z$, where initially
$z=d$. If $2a>3s+j$, increase $z$ to at least
$$\min(H-t,\lceil3t-4t^3/R^2\rceil)-c,$$
omitting the second term in the minimum if $2t<R$.
For the $j$ far points use $z'=\max(z,\lceil\sqrt{R^2-t^2}\rceil-c)$.
Check the following necessary degree inequalities with $v=v_0$
$$
\begin{aligned}
 j\pi(z')+(s-j)\pi(z)+(m-s)\epsilon+
 v(\pi(p)+\pi(q)-2\epsilon)&\le G,\\
 2(jz'+(s-j)z)-s(s-1)&\le G,\\
 2jz'-j(j-1)&\le G.
\end{aligned}
$$

## A common partner

Put $h_1=m-2c-p-q-2s$. The computation gives $h_1>s$ after the
degree tests. The two pivots have at least $m-2c-p-q$ common successful
partners. Deleting partners and either completion outside $I$ costs
at most $3s$, so some common partner remains. Its two completions
must be the two endpoints, in reverse order, since they differ by
$L$. All such partners have one label $\theta$ and the fixed
triple sum is $L+\theta$.

In fact deletion costs at most $2s$. A given point outside $I$
cannot occur as the completion of a partner in $I$ under both
pivots. Otherwise it lies in $U$ by closure, and the two partners
differ by $L$. They are the endpoints, so that outside point has
label $\theta$, contrary to the definition of $I$. Thus the common
fibre has size at least $h_1$, and the two endpoint fibres have
sizes at least $v=\max(v_0,h_1)$. Repeat the first degree inequality
with this $v$.

We use one elementary rigidity fact in both cases below. Let
$X,Y,Z$ be finite sets with $|X|=|Z|$ and put
$M'=\sum_{y\in Y}|R_y(X)\setminus Z|$. If $M'<|Y|-1$ then
$M'=0$. Indeed there is $y_0$ with $R_{y_0}(X)=Z$. Let the
translation stabilizer of $X$ have order $l$. It is finite for
nonempty $X$. Every bad row loses at least $l$ points because the
sets being compared are unions of whole stabilizer cosets. At most
$l$ pivots give good rows. A positive loss would therefore be at
least $l\max(1,|Y|-l)\ge |Y|-1$.

## The common label is an endpoint

Reverse the arc if necessary to put $\theta=0$. Let $X,Y$ be the
fibres at $0,L$, of sizes $A',B'$ respectively, and let $p,q$
refer to these endpoints in that order. Test both orders. Write
$r=m-s-A'-B'$ for the number of intermediate labels. At the chosen
pivot of label $L$ every success with both other entries in $I$ uses
two labels zero. Therefore $A'\ge m-c-q-2s$.

Set $M'=\sum_{y\in Y}|R_y(X)\setminus X|$. A pivot of label zero
reflects $I$ into the same label interval. Successes from a pivot
in $X$ with one of the other entries in $X\cup Y$ give exactly
$2(A'B'-M')$ ordered triples over these pivots. In the remaining
successes both other entries are intermediate or both are outside.
Every ordered pair determines its third point. Similarly a pivot
in $Y$ uses two zero labels or an outside point. Thus the sums of
the failures on $X,Y$ are bounded below respectively by
$$
 D_0=A'(m-2B')-r^2-s^2+2M',\qquad
 D_1=B'(m-A'-2s)+M'.
$$
Require $D_0+D_1+s(c+z)\le D_*$. The rigidity fact allows just
$M'=0$ and $M'\ge B'-1$. All lower bounds in the second case
use the latter endpoint.

Let $w=s$ initially. There is one optional improvement. If
$r=0$ and $B'-c-q\ge s>0$ then at the chosen pivot of label $L$
at least $s$ partners with label $L$ complete in $A$. The completions
have label $-L$ and fill $O$. If $3L=0$ modulo $2\pi$ then
$$|S|^2=A'^2+B'^2+s^2-A'B'-A's-B's.$$
When this is strictly less than $R^2$, we must have $3L\ne0$.
No pair between $X$ and $O$ can then complete in $A$, as its
completion would have label $2L$. In this case use $w=0$.

For a point of $O$ at most $w$ partners from $X$ complete in $A$.
For an intermediate point at most $r$ do so. Each point has at
most $k$ further partners on exact triples. Hence the two groups
contribute at least
$$
 U=[A'-w-k]_+,\qquad V=[A'-r-k]_+
$$
internal defects per point **against** $X$, where $[u]_+=\max(u,0)$.

There is a further disjoint payment inside $X$ if $M'=0$ and
$2B'>A'$. The stabilizer order divides $A'$ and is at least $B'$,
so $X$ is one whole coset. The coset $\kappa-X-X$ contains $Y$
and has no other originals, since the character kills the stabilizer
and the whole coset has label $L$. Each missing point is the
completion of $A'$ ordered pairs in $X$. Subtract at most $A'$
diagonals in total. For any one missing point and exterior original
there can be at most one unordered exact chord through both.
We obtain an internal defect payment
$$ E=[(A'-2k)(A'-B')-A']_+ .$$
Use $E=0$ in the other cases. We can now require
$$
\begin{aligned}
 g_0&=\max(A'\pi(p),D_0-cA',sU+rV+E),\\
 g_1&=\max(B'\pi(\max(q,m-A'-2s-c)),D_1-cB'),\\
 g_0+g_1+s\pi(\max(z,U))+r\pi(V)&\le G .
\end{aligned}
$$
The extra per-row bound at $Y$ again uses the two zero labels.
No endpoint case survives.

## The common label is interior

Write $A'\le B'$ for the endpoint sizes in either order,
$T\ge h_1$ for the common fibre size and $r=m-s-A'-B'-T$.
Write $Q$ for the number of successes with labels $0,L,\theta$
in that specified order. Then
$Q\le\min(A'B',A'T,B'T)$.

At any outside point, completions with partners of label $\theta$
cannot be in $I$. The same point cannot have partners from both
endpoints completing in $I$, since the completions would be
endpoints and the pivot would have label $\theta$. At most $s$
further partners complete in $O$. Thus among partners in the three
named fibres, at least $U=[A'+T-s-k]_+$ give defects. At a
remaining intermediate pivot, partners at the two endpoints can
complete only at other intermediate points outside the three
named fibres or in $O$. Indeed if the pivot lies below $\theta$,
one reflected label is above $L$, the other strictly between zero
and $\theta$. The case above $\theta$ reverses this. Therefore
$V=[A'+B'-r-s-k]_+$ endpoint partners per such pivot are defects.
Counting also the transposes gives $2(sU+rV)\le G$.

Count successes with first pivot at either endpoint. When both
partners are in $I$, their label sum is literal, since $L<\pi$.
They either give the three named fibres or both lie strictly
between $\theta$ and the same endpoint. This gives at most
$4Q+r^2$ successes. For one outside partner there are at most
$2sB'$, by placing that partner and using the outside-pivot
observation above. Two outside partners contribute at most $s^2$.
Subtracting the degree requirements on the other fibres gives
$$
 (A'+B')(m-c)\le
 4Q+r^2+2sB'+s^2+
 G-s\pi(\max(z,U))-r\pi(V)-T\epsilon .
$$

The only remaining counts have $s=1$, $r=0$ and
$A'=B'=T=l=k+3$, with $25\le l\le30$ and $n=4l-2$ even.
The last inequality forces $Q>l^2-l+1$. Apply the rigidity fact
to the three named fibres with $M'=l^2-Q$. All three are complete
cosets of the same subgroup of order $l$.

Pairs at the two endpoints require labels $L+\theta$ and
$\theta-L$ respectively. These are distinct modulo $2\pi$ and
outside $I$. Only one of the two endpoint sets can have any such
completions, and the single outside point accounts for at most
$l$ ordered pairs. For each endpoint and each exterior original,
at most $l-1$ ordered pairs can be on exact exterior triples,
by matching for odd $l$ and the second geometric count for even $l$.
Consequently the total ordered defects within the two endpoint
fibres alone are at least
$$ 2l(l-1)-l-2k(l-1)=5l-6. $$
The common fibre has degree sum at least $l$ by parity. The outside
point needs at least $2l-1-k=l+2$ defects. We obtain
$G\ge7l-4$ whereas $G\le7l-9$, a contradiction.

## Arithmetic scope

The [rational test](deep_cut_96.py) checks the 120 size pairs.
It considers 75,831 triples of outside count, larger endpoint degree
and far count. After the common-partner tests it keeps 2,383
distinct parameter choices. There are 3,768 endpoint counts and
7,241 interior counts to test, with 18 parameter choices reaching
the final equal-size argument. Run `python -B triples/deep_cut_96.py`.
The calculation uses exact fractions, including for the sine and
square-root comparisons. The [independent scan](deep_cut_96_audit.py)
uses all 123,976 integer choices of $B$ in the displayed intervals,
both endpoint orders and all remaining admissible values of $M'$.
Run `python -B triples/deep_cut_96_audit.py` for that scan.
Geometry and the group interpretation
remain mathematical inputs. This result alone does not claim a
global threshold of 96.
