# Chords of a segment in the real group order

This estimate applies to [actual segments](fan-labels.md#actual-segments-and-classes).
On a compact component the step must follow the real circular order,
without winding around the circle during the segment. An arbitrary
arithmetic progression in an abstract group need not have this property.

Let the original points on the segment be numbered $0,\ldots,S$,
$s=S+1\ge37$. Measure distance in steps. The period of a compact
component is a real number $P>S$. Distinguish it from the **order**
$q$ of the step in the group, which can be infinite. Suppose the
collinear sum in these coordinates is $\sigma=S+C$ with
$0<C\le D=S-C$. Suppose also $q>3S-\sigma$ if finite. These
hypotheses give just one literal sum in $[0,3S]$. In particular the
third intersection of a chord belongs to the same smooth component.

At an original off the cubic count exact lines through two different
segment points, omitting tangencies at those points. Their number
$T$ satisfies
$$
 T\le\max\left(
 \left\lfloor\frac{2D+1}{5}\right\rfloor,
 \left\lfloor\frac{s+18}{5}\right\rfloor,
 \left\lfloor\frac{S+10}{4}\right\rfloor
 \right). \tag{1}
$$
We call such directions marks. For a marked pair $i<j$ either
$i+j<C$ (low) or $i+j>\sigma$ (high), since otherwise the third
point would be another original or a removed tangency. Reversing
the order sends high to low with parameter $D$. Low pairs use
different endpoints and different sums. Indeed a sum fixes the
third point and hence the whole line through the exterior original.
With low marks only, the sum of the $2T$ distinct nonnegative
indices is at least $T(2T-1)$ and at most
$T(C-1)-T(T-1)/2$. This proves the first bound, also after reversal.

## Order of the traces

Suppose both kinds occur. Use [projection to the pencil](pencil-grid.md#the-residual-relation)
on the real normalization. Over an interval of directions with three
distinct real preimages there are three injective tracks with disjoint
interiors, also disjoint from those of other intervals. Two merge at
each simple fold. A triple ramification has one real preimage on either
punctured side. There cannot be an unbranched all-real covering with
a mark. All three points of that mark lie on the same normalization
circle, so their velocities would have the same sign there, contrary
to the fixed group sum in a neighbourhood of the mark.

In a marked interval the pairs merging at the two ends must differ.
The same pair at both ends would use a whole normalization circle,
leaving no room for the third track there. Thus the three tracks
constitute a proper subarc in the circle, in left, middle, right
order. Orient the pencil interval so that the two outer tracks
increase and the middle decreases, using the opposite signs at
each fold. The right and middle meet initially, the left and middle
finally. On a compact smooth component these are group orientations.
At a solitary node the punctures are nonreal.

On a noncompact smooth component the group order is an interval
of the normalization circle. Between two marks on the same pencil
interval there is no crossing of a real puncture. A cusp preimage
is ramified. At a split node the two punctures lie in the same
fibre. A crossing through its interior would move two tracks to the
other component and cannot be repeated on this interval.

## Both kinds in one interval

In the compact case put $g=P-S$. At a low mark the three lifts
$i,j,C-g-i-j$ lie in $(-g,C)$. Sort them as $a<b<c$, with $b\ge0$.
For a high mark the lifts $i',j',\sigma+P-i'-j'$ lie in $(C,P)$.
Write them as $d<e<f$, with $e\le S$. The latter sum exceeds the
former by $2P$.

Lift the whole proper subarc into an interval of length less than
$P$. The sum is constant there. Moving the first slot to the end
adds $P$, so the rotation from sorted order is fixed within each
kind on that interval. A rotated low triple spans the entire high
range $[C,S]$ on the circle. Indeed both $[b,a+P]$ and $[c,b+P]$
contain that range. Reflection gives the dual statement. Since
traces of different intervals have disjoint interiors, a rotated
mark forces all opposite marks onto its interval.

For two kinds in the same interval the equal sums allow, up to a
common translation by whole periods, precisely the following choices.

| Low | High | Consequence |
|---|---|---|
| $(a,b,c)$ | $(e-P,f-P,d)$ | $e-P\le-g<a$ and $d>c$ |
| $(b,c,a+P)$ | $(f-P,d,e)$ | both kinds rotated |
| $(c,a+P,b+P)$ | $(d,e,f)$ | $c<d$ and $b+P>f$ |

In the first and third rows the outer coordinates would move in
opposite directions. In the middle row all marks lie on this interval.
Its length gives $a<f-P<0$ and $f>a+P>S$. Thus $b,c$ are selected
at a low mark and $d,e$ at a high mark. In each kind these are
fixed slots moving in opposite directions. The high marks come first.

In the noncompact case a sorted low triple has two indices below
$C$ and a last entry greater than $S$. A high one has first entry
below zero and two indices above $C$. In a common interval the
comparisons of the sorted entries from low to high are $>,<,>$,
so the selected slots again move in opposite directions, and the
two kinds are consecutive groups. They cannot occupy separate
intervals. A cyclic rotation of a low triple would span the arc
between the second and third sorted entries, including the high
indices. For a rotated high triple the first and second entries
play the same role. Without rotations each span contains the same
mean $\sigma/3$, contradicting disjointness.

Now count the gaps within the two kinds, $T-2$ altogether. The
selected positive increment $u$ is an integer. The selected negative
one has absolute value $u+v$, so the other increasing displacement
$v$ is also a positive integer. The two selected tracks per kind
lie in the segment between the marks. Their ranges are disjoint
by projection. After four initial sites there is room for
$\sum(2u+v)\le s-4$. Compared with five per gap, savings come
only from $(1,1)$ and $(1,2)$. There are at most three and six
of these respectively by the [translated intersection bound](pencil-grid.md#the-residual-relation).
The equal pair gives two readings and the unequal pair gives one
in the specified order. Each starting pair determines its direction
and the following gap. A common three-torsion shift is impossible
by the order of the step. Hence $5(T-2)\le s-4+6+6$, proving the
second bound of (1).

## Separate compact intervals

Neither kind rotates. Every low interval would contain the mean
$(C-g)/3$ and every high interval the mean $(\sigma+P)/3$ modulo
$P$. Thus each kind uses just one interval. Reflect the high indices
and reverse time on their interval. Both lists now have the low
description with parameter $C$ or $D$ and with the same $g$.
The two outer entries $x<z$ increase and the middle $y$ decreases.

When $g$ is integral, $q=P>S+D$ forces the third point to be
negative in both descriptions. It remains the first slot and the
middle index drops by at least two per gap. For uniform notation
one may add the same small positive fraction to this negative slot
at each mark, leaving it negative. This preserves the increments,
the ordering and the strict upper bound on the sum.

Otherwise the third point alone has fractional part $\rho=\{-g\}$.
Let $X,Y,Z$ be the floors of the sorted entries. Denote a negative
first slot by state $N$, and otherwise use the name of the fractional
slot. Use the integer
$$
 V=2(Y-\max(0,X))+b,\qquad
 (b_N,b_X,b_Y,b_Z)=(1,-1,1,0).
$$
In a list with parameter $C$, $1\le V\le C-1$. For $N$ the selected
indices satisfy $2Y+1\le C-1$. For state $Y$, use $x\ge0$,
$z\ge Y+1$ and $x+y+z<C$. In states $X,Z$, $Y>X$ and $2Y<C$.
The other list has the corresponding bound with $D$.

The floor sum is fixed. Let $i=\Delta X,j=\Delta Z$. Both are
nonnegative. Each is positive unless its slot changes from integral
to fractional. An exit from $N$ has $i\ge1$. Before the correction
the fall is at least $2(i+j)$ from state $N$, and $2(2i+j)$
otherwise. Adding the old correction and subtracting the new one
gives these lower bounds.

| From / to | $N$ | $X$ | $Y$ | $Z$ |
|---|---:|---:|---:|---:|
| $N$ | 4 | 6 | 4 | 3 |
| $X$ | — | 6 | 4 | 3 |
| $Y$ | — | 4 | 6 | 5 |
| $Z$ | — | 3 | 5 | 6 |

A fall of three requires $i=1,j=0$ on entry into $Z$ or $i=0,j=1$
from $Z$ to $X$. In every such gap the two positive displacements
are precisely $\rho,1-\rho$ in some order. Reflection with time
reversal restores these same displacements on the original circle.
There are at most six such gaps **across both lists together** by
the translated intersection bound. The negative jump is a full step,
excluding the common three-torsion exception. Therefore
$$4(T-2)\le C-2+D-2+6,$$
which gives the last term of (1). This proof uses no monotonicity
assumption on a ratio of speeds.

## Application to a class using one path three times

Use the first $s$ points of any path at least that long. Original
adjacency on the component is preserved. The following values of $s$
are excluded in a violation on the indicated cubic.

| $n$ | smooth originals $m$ | $s$ |
|---|---|---|
| 75 | 59–60 | 56 |
| 76 | 57–59 | 56 |
| 77 | 59–61 | 57 |
| 79 | 62–63 | 58 |

Put $k=n-m,\ \ell=n-s,\ f=n-4-2[3\mid n],\ \epsilon=[2\mid n]$.
Let $H$ be the number of ordered triples of distinct collinear
indices, allowing lines containing additional originals. There are
$N=s(s-1)-H$ ordered pairs with no third distinct segment point.
Let $B$ count exact triples with two segment points and one other
original, including tangencies. Then
$$
 2B\ge N-2f+\epsilon\ell,\qquad
 6B\ge N+2\ell(s-\ell+1)-2f. \tag{2}
$$
At least $N-2B$ ordered pairs within the segment are defective.
Use the degree sum within the segment for the first inequality.
For the second add twice the cross defects, at least
$2(s\ell-2B-\ell(\ell-1))$. Let $b(H)$ be the least integer
satisfying both lower bounds. Matching gives $B\le\ell\lfloor s/2\rfloor$.
This excludes $H=0$. At an actual triple the collinear sum belongs
to the step coset in the required coordinates. That coset is thus
closed under completion.

For finite order $q$, let $u\in[s,m]$ count all originals in the
coset. The [four-step grid count](pencil-grid.md#a-finite-closed-grid)
gives at most $\lfloor(q+45)/8\rfloor$ chords to an exterior point,
including tangents, since $q\ge s$. Only the $k$ originals outside
the smooth locus can supply these chords and a singular original
supplies none. Cross pairs require at least
$(n-u)(2u-n+1)-f$ such incidences in both orders. Thus
$$ q\ge 8\left\lceil\frac{(n-u)(2u-n+1)-f}{2k}\right\rceil-45. $$
The least right side occurs at $u=m$ in these rows and exceeds
$3S/2$. At most two sums occur in $[0,3S]$.

Write $G_s(t)$ for the number of ordered distinct indices of
literal sum $t$. In [the integer check](orchard_segment.lean),
`triangle` counts unrestricted nonnegative triples. Inclusion
and exclusion removes indices at least $s$. Remove three times
the number of solutions to $2i+j=t$ in range and restore twice
the all-equal count. For two sums $t,t+q$ use
$H=G_s(t)+G_s(3S-t-q)$ by reversal. We check
$$ b(H)>(m-s)\lfloor s/2\rfloor+k\lfloor(q+45)/8\rfloor $$
for all $q$ from the lower bound through $3S$ and $0\le t\le3S-q$.

For one sum take $\sigma\le3S/2$ by reversal. The matching test
leaves only $0<C=\sigma-S\le D=S-C$. For finite order this
single lift in $[0,3S]$ implies $q>3S-\sigma$.
A smooth original off the segment on the same cubic gives at
most $\lceil D/2\rceil$ chords. To see this, low pair sums are
$a<C$, high ones have the form $2S-b$ with $b<D$. A fixed
completion determines each of $a,b$ uniquely when present. If
both occur then $a+b=2S-q<C$. There are at most
$\lfloor(a+1)/2\rfloor$ and $\lfloor(b+1)/2\rfloor$ pairs at
the two sums, giving the claimed bound also in combination.
A tangent through two segment points has indices $2i+j=\sigma$.
There are at most $\lceil s/2\rceil$ possible $i$ in total.
Each such line can serve just one exterior original. With $T_0$
the right side of (1) we check
$$ b(G_s(\sigma))>(m-s)\lceil D/2\rceil+kT_0+\lceil s/2\rceil . $$

[OrchardPath.segments](orchard_path_scan.lean) checks these ten
rows by kernel reduction. The [independent replay](audit_segment.py)
counts unordered triples directly, tries both orientations and
checks the 13 possible transitions above. It examines 14,251 pairs
of sums and 1,681 single sums. The minimum excesses in the last
two strict comparisons are 109 and 11 chords respectively.
The projection, real order, group and counting interpretations
in this note are mathematical inputs to the numerical theorem.
