# Counting short gaps by the mean value theorem

This is an alternative proof of the finite closed-grid estimate in
[pencil-grid.md](pencil-grid.md#a-finite-closed-grid). For a fixed
exterior point, consecutive marked directions have disjoint open
gaps. Each gap supplies one direction at which a ratio of root
velocities equals the ratio of the two positive jumps. A univariate
sextic bounds the number of such directions. Equal jumps give a
cubic instead.

Only a finite closed grid is considered here. The argument does not
give a bound for intersections of arbitrary translated residual
relations, or for gaps measured in ranks of a nonuniform subset.

## Statement

Let $C$ be a real projective cubic of full degree with no line
component. Write $G$ for its smooth real group, with collinear sum
$\kappa$. Let $H$ be a finite grid of $h$ smooth points closed under
$(p,q)\mapsto\kappa-p-q$, including $p=q$. Fix a real point $E$ off
the cubic. Mark any family of $T$ directions through $E$, each
containing at least two distinct sites of $H$. The third cubic
intersection, possibly repeated, is also a site of $H$.

For every integer $t\ge2$ the estimate is
$$
  2tT\le h+6t-3+t(t-1)(t-2).
$$
In particular $10T\le h+87$. There is no order condition on a short
translation in this proof. The case of no marks is immediate.

## A pencil chart

Use a basis $U,V,E$ of homogeneous representatives. A point on the
line of parameter $v$ has coordinates $U+vV+xE$ up to scaling. The
only point omitted on this line is $E$, which is off the curve.
Writing the defining form as $F$, we have
$$
 F(U+vV+xE)=Ax^3+B(v)x^2+C_1(v)x+D(v),
$$
where $A=F(E)\ne0$, and the remaining coefficients have degrees at
most one, two and three. Set
$$
 s=3Ax+B,\qquad P=B^2-3AC_1,\qquad
 Q=2B^3-9ABC_1+27A^2D.
$$
The depressed polynomial satisfies
$$
 s^3-3Ps+Q=27A^2 F(U+vV+xE).
$$
It has no polynomial root of degree at most one. Indeed such a root
would give $x=a+bv$, and the entire projective line spanned by
$U+aE$ and $V+bE$ would lie on the cubic.

For any real $k$ admitting a real solution of $d^3 k-3d+1=0$,
the polynomial $Q^2-kP^3$ is nonzero. Otherwise $Q\ne0$ by the
no-root condition, and $P\ne0$. The equality forces $P\mid Q$ by
unique factorization. Writing $Q=PR$ gives $R^2=kP$ and
$\deg R\le1$. Now $dR$ is a forbidden root. In particular this
works for $k=4$ with $d=-1$.

The discriminant has the sign of $\Delta=4P^3-Q^2$. In homogeneous
direction coordinates this is a nonzero form of degree six. Three
distinct real roots occur exactly at $\Delta>0$. At a marked
direction with $\Delta=0$ the two distinct sites are smooth, so
there is a simple and a double root. At the double root $u$ one
has $P=u^2$, $Q=2u^3$, $u\ne0$. The partial derivative in the
direction parameter is nonzero by smoothness. Thus
$$
 \Delta'=-4u^3(Q'-3uP')\ne0.
$$
Such a mark is the end of just one positive interval.

Choose the missing direction of the chart as follows.

* If $\Delta$ is negative somewhere, omit a negative direction.
  Every positive interval is bounded and there are at most three.
  Each uses two zeros with multiplicity, since a shared endpoint has
  multiplicity at least two.
* If $\Delta$ is nonnegative and has a zero, omit a zero. It is
  unmarked by the simple-zero observation. The resulting polynomial
  has degree below six, and its nonnegativity on the real line gives
  degree at most four. There are at most two distinct finite zeros.
* If $\Delta>0$ everywhere, omit an unmarked direction and use one
  interval.

In each case use just the subinterval from first to last mark of
each occupied interval. A single mark needs no gap.

## A common unit of length

On the smooth real locus use the differential $\omega$ defined on
a local representative $X$ and its tangent velocity $\dot X$ by
$$
 \det(X,\dot X,W)=\omega(\dot X)\,D F(X,W)
 \quad\text{for every }W.
$$
Here $D F(X,W)$ is the first derivative in direction $W$. Both
linear forms in $W$ vanish on the tangent plane. Both scale by the
square of any change of representative, including a variable
rescaling of $X$. This gives a smooth nonvanishing differential on
the real smooth locus.

To see translation invariance, first reflect through a fixed
smooth point $R$. Write the reflected point as $Y=aX+bR$. Where
the three points are distinct, $ab\ne0$ and
$$
 a\,D F(X,R)+b\,D F(R,X)=0.
$$
Consequently $D F(Y,R)=-a^2 D F(X,R)$, while
$\det(Y,\dot Y,R)=a^2\det(X,\dot X,R)$. Thus reflection reverses
the differential. Any translation by $g$ is the composition of
reflections through $R$ and $R-g$. At a given initial point $x$
one can choose $R$ so that both triples have distinct points.
The excluded values of $R$ are singletons and fibres of doubling,
hence finite. The real smooth group is infinite. The two secant
formulas are regular locally for this choice, proving preservation
of $\omega$ at $x$.

The nonempty grid $H$ is a coset. Translation by the difference of
any two sites preserves $H$. Each simple oriented arc with endpoints
in $H$ and no other site in its interior has the same absolute
$\omega$-length, say $\delta$. Indeed orient two such arcs
positively and translate their initial sites to agree. Integration
of $\omega$ gives a local increasing coordinate, so the two arcs
parametrized by positive length agree near the start. They agree up
to the shorter length by local uniqueness and continuity. If one
continued farther it would have an interior site. This comparison
also works for arcs initially on different components. Only the arcs
actually traversed between marks need to be compared.

## Velocities in a gap

On a positive interval write $s_1<s_2<s_3$ for the three depressed
roots. They vary smoothly in its interior, and extend continuously
to the limiting marks. Their paths have disjoint interiors since
the direction is single-valued at every site. At a simple tangency
the two merging paths have opposite signs of $\omega$. The arc
lengths to the endpoint are finite since the paths there are pieces
of the smooth real curve in a local regular coordinate.

Along the branch $X_i=U+vV+x_i(v)E$ the numerator
$\det(X_i,\dot X_i,E)$ is $\det(U,V,E)$. Differentiating in $x$
gives $D F(X_i,E)=(s_i-s_j)(s_i-s_k)/(9A)$ where the indices are
distinct. The three velocities in the differential coordinate are
$$
  u_i=\frac{9A\det(U,V,E)}{(s_i-s_j)(s_i-s_k)}.
$$
They sum to zero. The two outer velocities have the same sign and
the middle velocity has the opposite sign. The outer paths stay
distinct even at marked tangencies.

In a gap between consecutive marks the absolute increments of the
two outer paths are $a\delta,b\delta$ for positive integers $a,b$.
The middle path travels $(a+b)\delta$. Take primitives of the two
outer velocities, continuous at both ends. Cauchy's mean value
theorem gives an interior direction with
$$
 \frac ab=\frac{u_1}{u_3}=\frac{s_3-s_2}{s_2-s_1}.
$$
There is no need for finite derivatives at the marked endpoints.

## Six readings per positive split

At such a direction the three roots, whose sum is zero, are
proportional to $(-(a+2b),b-a,2a+b)$. Substitution gives
$$
 Q^2=k(a,b)P^3,\qquad
 k(a,b)=
 \frac{(a-b)^2(a+2b)^2(2a+b)^2}{(a^2+ab+b^2)^3}.
$$
For this $k$ take $d=(a^2+ab+b^2)/((a+2b)(2a+b))$ in the
no-root argument above. Thus the equation is a nonzero polynomial
condition of degree at most six. Its solutions include both orders
of $(a,b)$. When $a=b$, it reduces to $Q=0$, giving at most three
directions.

The open gaps are pairwise disjoint, so the chosen directions are
distinct. Read each gap in both orders. A fixed positive ordered
split receives at most six readings, including the two readings at
each of at most three directions in the equal case. Therefore at
most $3(j-1)$ gaps have cost $j=a+b$.

## The site budget

For $r\le3$ occupied intervals the number of gaps is $T-r$. For
each gap count the three half-open paths, including the starting
sites and excluding the final sites. Add the three final sites of
each occupied interval. The total with multiplicity is
$2\sum j+3r$. Coincidences occur only at the ends of the intervals
and lose at most two sites per interval. Hence $2\sum j+r\le h$.

Raising all costs below $t$ to $t$ adds at most
$3\sum_{j=2}^{t-1}(j-1)(t-j)=t(t-1)(t-2)/2$. Combining gives
$$
 2tT\le h+(2t-1)r+t(t-1)(t-2)\le h+6t-3+t(t-1)(t-2).
$$

## Lean status

The real polynomial supplied by any pencil chart, the affine
change of root variable and the exclusion of affine roots are in
[PencilAxes](../../Orchard/PencilAxes.lean) and
[PencilPolynomial](../../Orchard/PencilPolynomial.lean).
[PencilRatio](../../Orchard/PencilRatio.lean) proves the nonzero
sextic and the two root counts.
[PencilMeans](../../Orchard/PencilMeans.lean) uses Cauchy's
theorem and the root-difference identity.
[PencilGaps](../../Orchard/PencilGaps.lean) counts disjoint gaps,
and [PencilTotal](../../Orchard/PencilTotal.lean) gives the finite
grid estimate for all thresholds. The separate half-open site
count is proved in [GridPacking](../../Orchard/GridPacking.lean).

The passage from a real curve to the ordered paths, differential
coordinates and uniform site lengths still requires Lean proofs.
The reduction to disjoint gaps keeps these obligations distinct from
the translated-intersection problem for general rank spacings.
