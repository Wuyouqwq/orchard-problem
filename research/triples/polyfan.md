# Polygon sides and two tests at a G vertex

Use the real projective arrangement of [the two-flag calculation](flanks.md).
Each support has at least fifteen vertices. Ordinary, regular and high
vertices have multiplicity two, three and at least four respectively.
A G vertex is regular, has only regular neighbors, and has no failed
(nontriangular) sector. All orders of rays here are cyclic and may be
reversed together with the labels.

We use three local exclusions. The first concerns two flags with
apices on the same polygon side. The other two use a regular $w$
with a G neighbor $V$. We refer to them as the cold and hot tests.

* **Cold.** The order at $w$ is $(V,a,X,b,X',c)$, with $X,X'$
  ordinary and the unique failure between $b$ and one of the
  ordinary neighbors. Neither $a$ nor $c$ has a failed sector or a
  high neighbor. The two ordinary vertices have one failed sector in
  total. This is impossible.
* **Hot.** The order at $w$ is $(V,a,d,b,X',c)$ with $d$ of
  multiplicity at least three and $X'$ ordinary. The other three
  neighbors of $V$ besides $a,w,c$ are G. Write the orders at
  $a,c$ as $(w,V,R,T,U,d)$ and $(w,V,L,T',U',X')$. Suppose
  the four sectors $awd,cwX',TaU$
  and $U'cX'$ are triangular. This is impossible. There is no
  restriction on the multiplicity of $U,U'$ or on the other
  sectors at $w$.

Here $ABC$ as a sector has vertex $B$ and bounding rays towards
consecutive neighbors $A,C$. With a sector's two neighbors on
a common support, the face is triangular. Indeed in the convex
lift the segment joining those two vertices is a boundary edge
of the face. We also use that four consecutive neighbors at a
regular vertex have first and last on opposite rays of a support.

## The condition on the two ends

Let $WY$ be an edge of any face of length at least four. Read the
neighbors on this face as $X,W,Y,Z$ in order. Assume $W,Y$ regular.
On the other side of $WY$ let there be a triangle with G apex $V$.
Require the next neighbors $L,R$ beyond $V$ at $W,Y$ to be G. In
particular the orders of neighbors up to reversal at these two
vertices are
$$
 (X,Y,V,L,w_0,D),\qquad (Z,W,V,R,w_3,E).
$$
The extra conditions are just that the sectors between $w_0,D$ and
between $w_3,E$ at the respective vertices are triangular.
Then **at least one of the flags on $LV,VR$ with apices $W,Y$ is
double**. Neither the length of the face nor the two sectors $DWX$
and $EYZ$ need any further test.

To reduce to collinearity, take consecutive columns
$v_0,L,V,R,v_4$ and use the notation of the
[quadrilateral argument](forced-edge.md#the-two-exterior-intersections-cannot-align).
At $V$ the consecutive rays to $L,W,Y,R$ put $L,V,R$ on one
support. The first row is $WY$. The regular vertex $w_0$ has
consecutive neighbors $v_0,L,W,D$ by the three triangles there.
The third of these triangles uses exactly the sector $w_0WD$.
Thus $D$ is on $r_0=v_0w_0$. Likewise $E$ is on $q_4=v_4w_3$.
We get
$$ U_1=D,\quad U_2=WX\cap YZ,\quad U_3=E . $$
If both flags were single, the opposite G apices would give
collinear $U'_1,U'_2,U'_3$. The [two determinants](flanks.md#two-determinants-on-the-same-strip)
would make $D,U_2,E$ collinear as well.

## A support separating the two extensions

Choose a convex lift of the face by fixing the signs of the
supporting linear forms. Use coordinates $(u,v,y)$ given by the
forms vanishing on $YZ,WX,WY$, respectively, with signs positive
in the face. They are independent because the three lines are not
concurrent. Use positive representatives
$$
 W=(1,0,0),\quad Y=(0,1,0),\quad
 X=(1,0,s_0),\quad Z=(0,1,t_0),\qquad s_0,t_0>0.
$$
Indeed $X$ cannot be on $YZ$ and $Z$ cannot be on $WX$. A support
of the convex face meets it in just a vertex or a single edge,
and the vertices at a genuine corner are extreme rays.
This also explains the length restriction.

Take the side at $X$ other than $XW$. Its form, oriented
nonnegatively on the face, is strictly positive at $W$. Since it
vanishes at $X$, its third coefficient is strictly negative. Scale
to
$$
 \ell(u,v,y)=s u+t v-y,\qquad s=s_0,\quad t\ge t_0>0.
$$
The inequality follows from testing at $Z$. In the triangle across
$WY$ use the lift sharing the edge from $W$ to $Y$. The signs of
$u,v$ remain positive in the open triangle while $y$ changes sign.
Its apex has the form $V=(\alpha,\beta,-h)$ with all three
parameters positive. For example, $V$ cannot lie on $WX$ because
$WV$ is another support at $W$.

Along the projective support $WV$ start at $W$ going away from $V$.
The positive lifts on this half-turn before returning to $W$ are
proportional to $\lambda W-V$ as $\lambda$ decreases from
$+\infty$ to $-\infty$. In particular the first vertex on this
ray has lift $D=(d,-\beta,h)$ for some real $d$. Since $\ell(W)>0$
and the open edge $WD$ meets no other support, $\ell(D)\ge0$.
There is no need for $XD$ to be a support. The same argument on
$YV$ gives $E=(-\alpha,e,h)$ with $\ell(E)\ge0$. Therefore
$$
 s d\ge \beta t+h,\qquad t e\ge \alpha s+h,\qquad d e>\alpha\beta.
$$
But $U_2=(0,0,1)$, so collinearity would require $d e=\alpha\beta$.
The proof allows $D$ or $E$ to be on the separating support.

## An ordinary apex opposite a G apex

On the other hand, suppose the two faces along $WY$ are triangles
$V W Y$ and $X W Y$ with $V$ G and $X$ ordinary. As before require
regular ends $W,Y$ and G neighbors $L,R$ immediately beyond $V$
there. If **either** $W$ or $Y$ has no failed sector, one of the
two flags on $LV,VR$ is double. The other sectors at $X$ can be
arbitrary. This is the [ordinary triangle argument](flanks.md#the-forced-double)
with its local hypotheses made explicit.

Say $Y$ has no failed sector. Use exactly the same five columns
and first row $w_0,W,Y,w_3$ as for the polygon. In particular
$W X=r_1$, $Y X=q_3$ by opposite rays, so $U_2=X$. The cyclic
order at $Y$ is $(W,X,B,w_3,R,V)$, where $X Y B$ is a triangle.
The consecutive neighbors $W,Y,B$ at $X$ put $B$ on $r_1$ by
ordinariness. The triangle $Y B w_3$ gives the consecutive neighbors
$B,Y,R,v_4$ at the regular $w_3$, using also the G star of $R$.
Thus $B$ lies on $q_4=w_3v_4$, and $U_3=B$.

If both flags were single, the same two determinants would imply
collinearity of $U_1,X,B$. But $X,B$ determine $r_1$, and
$U_1=q_2\cap r_0$ cannot lie on $r_1$. Indeed $q_2\cap r_1=W$
already has three supports $q_2,r_1,WY$, all different from $r_0$.
The first two differ from $r_0$ by their central columns and
$WY$ misses every central column. This proves the assertion.

## The cold test

Reflect as needed so that the only failure at $w$ is between
$b,X'$. That same face accounts for the one failure at $X'$.
Thus $X$ has four triangular sectors. The orders at $a,c$ are
$$
 (w,V,R,T,U,X),\qquad (w,V,L,T',U',X').
$$
The order at $V$ is $(a,w,c,L,M,R)$. For example, the triangle
across $Va$ from $w$ gives the same $R$ at $V$ and $a$.
At $X,X'$ the orders are $(w,a,U,b)$ and $(w,c,U',h)$, where
$h$ is the next vertex past $X'$ on $cX'$.

The two triangles on $Vw$ form a convex quadrilateral $V,a,w,c$
in their common lift. The four exterior side supports each have
one sign throughout the open union. The two boundary rays at
$V$ and at $w$ are two positions apart in a six-ray star, so
each corner is genuine. Use the [square frame](ring.md#the-first-ring)
$$
 V=(0,0),\quad a=(1,0),\quad w=(1,1),\quad c=(0,1).
$$
At $a$ the opposite rays put $U$ on $Va$ and $T$ on $aw$. At
$X$ the opposite rays put $U$ on $wX=cw$. Thus $U$ is the
horizontal point at infinity. Similarly $U'$ is the vertical
point at infinity. The orders $c,w,X,U$ and $a,w,X',U'$ give
$$ X=(1+x,1),\qquad X'=(1,1+y),\qquad x,y>0. $$
The point $U$ has a third support $UT$ by the triangle at $a$,
since $T$ on $aw$ differs from $a,w$. It has multiplicity exactly
three because $a$ has no high neighbor. Likewise $U'$ is regular.

Along the diagonal from $w$ away from $V$, the homogeneous
coordinates $(1,1,1-t)$ give the positive order for $t>0$, up
to the return to $V$. The triangle $wbX$ puts $b$ on $aX$ at
$t=x$ because $a,X,b$ are collinear. The support $cX'$ meets
the same diagonal at $t=y$. Thus $y\ge x$. Equality would make
the sector $bwX'$ triangular. Hence $y>x$.

By opposite rays the coordinates of three neighbors of $V$ are
$$
 R=aX\cap Vc=(0,-1/x),\qquad
 L=cX'\cap Va=(-1/y,0),\qquad M=(-1,-1,z)
$$
using homogeneous coordinates for $M$. The regular point $R$
has consecutive neighbors $T,a,V,M$ by the triangles at $a,V$.
The analogous statement holds at $L$. Intersecting $RM$ with
$aw$ and $LM$ with $cw$ gives
$$
 T=\left(1,\frac{x-z-1}{x}\right),\qquad
 T'=\left(\frac{y-z-1}{y},1\right).
$$
In particular $T$ is finite and below $a$. The next vertex on
$aw$ from $a$ away from $w$ cannot pass $U'$.

At $U$ the neighbors $T,a,X,b$ are consecutive. Hence $b$ lies
on the horizontal support $UT$. Likewise the consecutive neighbors
$T',c,X',h$ at $U'$ put $h$ on the vertical support $U'T'$.
The diagonal point $b$ is therefore finite, so $x\ne1$, and
$$
 y_b=\frac{1}{1-x}=\frac{x-z-1}{x}=x-z .
$$
On $cX'$ we get
$$
 y_h=1+y\frac{y-z-1}{y}=y-z>x-z=y_b .
$$
From $T'$ to $U'$ the open edge follows the upward vertical ray
because the support $Va$ of height zero blocks the downward ray.
Consequently the next edge from $U'$ to $h$ follows the same
projective arc from negative infinity. It meets the horizontal
support $UT$ at height $y_b$ before reaching $h$, a contradiction.

## The hot test

### A synchronized pair of intersections

Take $V$ and the three consecutive neighbors $L,M,R$ at $V$ to
be G. As before, use the order $(a,w,c,L,M,R)$ at $V$ and the
square frame $V,a,w,c$. The relevant orders at $a,c$ are now
$$
 (w,V,R,T,U,d),\qquad (w,V,L,T',U',X').
$$
For the synchronization calculation only the orders matter.
The orders at $R,L,M$ can be read as
$$
 (a,V,M,Q,S,T),\quad(c,V,M,Q',S',T'),\quad
 (R,V,L,Q',N,Q).
$$
For instance $T$ is a neighbor of $R$ because the sector between
$R,T$ at $a$ is triangular. Each of the three stars is G, and
the triangles across $RM,LM$ from $V$ identify the same $Q,Q'$
at $M$ and the respective ends. The point $Q$ is regular and has
consecutive neighbors $S,R,M,N$. Thus $S,Q,N$ are collinear.
Opposite rays give
$$
 T=RM\cap aw,\quad Q=aR\cap LM,\quad N=QS\cap VM=Q'S'\cap VM .
$$
The supports at these intersections are distinct. In particular
$QS$ is the third support at $Q$, whereas $VM$ goes through $M$.

Write $P=ST\cap Va$ and $P'=S'T'\cap Vc$. The line $Vc$ contains
$V,R,S$ but cannot contain $T$, since $RT$ and $RS$ differ by
the consecutive rays at $R$. Thus $ST$ misses $V$ and $T$ is
finite on $aw$. Likewise $R$ is off $aw$, since $Ra,RT$ are
distinct and $a,T$ are on $aw$. In the order $c,V,R$ on $Vc$,
the last vertex cannot pass the intersection with $aw$.
By reflection we may write
$$
 P=(1,0,u),\quad P'=(0,1,v),\quad
 R=(0,-1,x),\quad L=(-1,0,y),\quad M=(-1,-1,z),
 \qquad x,y>0 .
$$
In these homogeneous coordinates one obtains
$$
\begin{aligned}
 T&=(x,x-z-1,x),\\
 S&=(0,x-z-1,x(1-u)),\\
 Q&=(z-x-y,-y-1,xy-y+z),\\
 N&=(z-x-y,z-x-y,ux+xy-x-y+z).
\end{aligned}
$$
The first and third formulas follow from the intersections above.
For the second take $TP\cap Vc$. The first coordinate of $Q$
is nonzero since otherwise $Q$ would lie at $aR\cap Vc=R$.
Normalize the diagonal point $N$ as $(z-x-y,z-x-y,j)$, possible
because $N\ne V$. Then
$$
 \det(Q,S,N)=(x+y-z)(x-z-1)(-j+ux+xy-x-y+z).
$$
The second factor is nonzero since $T\ne a$. Reflection gives
the same $j$ with $vy$ replacing $ux$. We conclude that
$$ ux=vy. \tag{1} $$

### The four triangular sectors

The triangles $awd,cwX'$ at $w$ put the actual neighbors $d,X'$
in the last slots of the orders at $a,c$ used above. They also
give $d\in cw$ and $X'\in aw$ by opposite rays at $w$.
The triangle $U'cX'$ and the ordinary vertex $X'$ give
$U'\in X'w$. Thus $U'$ is the vertical point at infinity on
$Vc$. The support $S'T'$ cannot cut the open edges $Vc,cU'$, and
it misses $c$ since $c,L,S'$ are three consecutive neighbors at
the regular $T'$ by the G star of $L$. These two edges exhaust
the positive vertical ray from $V$ up to infinity. Therefore
$v\le0$.

In the triangle $TaU$ the vertex $T$ is regular and has consecutive
neighbors $U,a,R,S$. Hence $U=P$. As the first vertex past $a$
on $Va$, it comes no later than the intersection with $cw$ at
horizontal infinity. Thus $u\ge0$. Equation (1) now implies
$u=v=0$, so $U$ lies on $cw$. Since $d$ also lies on $cw$,
the sector $Uad$ must be triangular. At $d$ the three consecutive
neighbors $U,a,w$ have the first and last on opposite rays,
forcing $d$ ordinary. This contradicts its prescribed multiplicity.
The argument did not use the multiplicity of $U$ or $U'$.

## Scope of verification

In [the Lean file](orchard_polyfan_sign.lean), `separates` checks the
strict determinant inequality of the polygon-side proof.
`wrongOrder` checks the height comparison in the cold test.
`positions`, `factorization`, `synchronize` and `synchronizeSigns`
check the coordinate identities and the signed synchronization
step in the hot test. The [independent audit](polyfan_audit.py)
uses the two raw, unnormalized intersections and expands their
cross product over the integers. These are ring and order calculations.
The construction of the local stars, the incidences read from
the neighboring triangles, the convex lifts and the projective
orders are geometric steps outside Lean.
