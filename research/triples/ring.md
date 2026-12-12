# Four full regular corners are impossible

A regular vertex has three supports. A G vertex is regular with
all neighbors regular and all six sectors triangular. A D vertex
is any other vertex. Call a regular corner of a quadrilateral
**full** when all four neighbors off its two boundary rays are G.
In the same real projective arrangement as in the
[pentagon argument](pentagon.md), a quadrilateral cannot have four
full regular corners.

## The first ring

Suppose all four corners $C_i$ are full. Read the indices modulo
four. Write $V_i$ for the apex of the exterior triangle over
$C_i C_{i+1}$. This triangle exists because the next neighbor around
the star is G. Read the neighbors of $C_i$ in order
$$ V_{i-1}, A_i, B_i, V_i, C_{i+1}, C_{i-1}. $$
The first four are G. The opposite rays give
$$ V_{i-1}, C_i, V_i\ \text{collinear},\qquad
 A_i\in C_i C_{i+1},\qquad B_i\in C_i C_{i-1}. $$
At $V_i$ the consecutive neighbors $B_i,C_i,C_{i+1},A_{i+1}$
put $B_i,V_i,A_{i+1}$ consecutively on a support $F_i$.

Use a projective frame sending the face to a unit square in order.
For completeness a face has a convex lift, by choosing the signs of
the supporting linear forms on it. The four positive corner lifts in
this cone have a dependence with alternating signs from the intersection
of the diagonals. Rescale the lifts to make the coefficients alternate
between $1$ and $-1$. The resulting linear map to the four standard
lifts of the square keeps the face edges in the affine segments.
This single frame works for all four corners. In local coordinates at
$C_i$ take $C_i=(0,0)$, $C_{i+1}=(1,0)$ and $C_{i-1}=(0,1)$.

Write $A_i=(-a_i,0)$ and $B_i=(0,-b_i)$ with $a_i,b_i>0$.
Indeed the point at infinity on each side is its intersection with
the opposite side support, so cannot occur between consecutive vertices.
It cannot be $A_i$ itself. The other two supports at $A_i$ lead to
$B_i,V_{i-1}$, neither on the opposite side. For $B_i$ this follows
by intersecting with $C_i C_{i-1}$. For $V_{i-1}$ use its triangle
with $C_{i-1},C_i$ and the third line at $C_{i-1}$. The argument
at $B_i$ is the reflection.

The segment from $B_i$ to $A_{i+1}$ on $F_i$ is below the square,
with endpoints $(0,-b_i),(1,-a_{i+1})$. Its complementary projective
arc meets the opposite side line $y=1$. This intersection cannot
be $V_i$, whose three supports are $F_i,V_iC_i,V_iC_{i+1}$.
Thus $V_i$ is in the open affine segment. The third line at $C_i$
has equation $y=-s_i x$ with $s_i>0$. The next one has equation
$y=(x-1)/s_{i+1}$. Intersecting gives
$$ V_i=\frac{(1,-s_i)}{1+s_i s_{i+1}},\qquad
 \frac{a_{i+1}}{s_i}+b_i s_{i+1}=1, $$
where the second identity uses $V_i\in F_i$.

## The second ring

Let $R_i,S_i$ be the exterior apices on $B_iV_i,V_i A_{i+1}$.
The apex on $A_i B_i$ is $P_i=F_{i-1}\cap F_i$.
Write $T_A,T_B$ for the next vertices beyond $A_i,B_i$ on
their respective lines from $C_i$. At $V_i$ the rays to
$R_i,B_i,C_i,C_{i+1},A_{i+1},S_i$ occur in that order. At $B_i$
the rays to $A_i,C_i,V_i,R_i$ are consecutive. Hence
$$ R_i=A_iB_i\cap C_{i+1}V_i,\qquad
 S_i=A_{i+1}B_{i+1}\cap C_iV_i. $$
At $R_i$ the rays to $T_B,B_i,V_i,S_i$ are consecutive by
the G stars at $B_i,V_i$. The same rule at $S_{i-1}$ and $P_i$
gives all three collinearities
$$ T_B,R_i,S_i,\qquad T_A,S_{i-1},R_{i-1},\qquad T_A,P_i,T_B . $$
In the last one the four consecutive neighbors of $P_i$ are
$T_A,A_i,B_i,T_B$. These outer apices need only be regular.

## A strict increase

Set $p_i=a_{i+1}-b_i$, $u_i=a_i/s_{i-1}$ and $v_i=b_i s_{i+1}$.
Thus $u_{i+1}+v_i=1$. Put
$$
 X_i=u_i\left(1+\frac{b_i}{1+a_{i-1}}\right),\qquad
 Y_i=v_i\left(1+\frac{a_i}{1+b_{i+1}}\right).
$$
We claim that
$$
 X_i+Y_i=1+p_{i-1}p_i,\qquad
 1+\frac{b_i p_{i-1}}{a_i}>X_i,\qquad
 1-\frac{a_i p_i}{b_i}>Y_i . \tag{1}
$$

Here are the details, with $a=a_i$, $b=b_i$, $f=b_{i+1}$,
$g=a_{i-1}$, $c=1/s_{i+1}$, $d=s_{i-1}$ and $e=s_i$.
The two lines through $P_i$ have equations
$x-p_{i-1}y+a=0$ and $p_i x+y+b=0$. In particular
$$ P_i=(-a-bp_{i-1},-b+ap_i,1+p_{i-1}p_i) $$
in homogeneous coordinates. Substitution in the lines $R_iS_i$
and $R_{i-1}S_{i-1}$ gives $T_B=(0,-\beta)$, $T_A=(-\alpha,0)$
with
$$
 \alpha=\frac{d(a+bp_{i-1})(1+g)}{a(1+b+g)},\qquad
 \beta=\frac{c(b-ap_i)(1+f)}{b(1+a+f)}.
$$
For example $R_i$ has homogeneous coordinates
$(a(c-b),-bc(1+a),b+ac)$ and $c>b$.
Thus $R_i S_i$ differs from the $y$ axis. Its displayed intersection
is finite. The reflected check works for $T_A$. Neither of these
next vertices can pass through the intersection at infinity with the
opposite side line, so $\alpha>a$, $\beta>b$. These give the strict
inequalities in (1). In particular $a+bp_{i-1}$ and $b-ap_i$ are
positive. Using $T_A,P_i,T_B$ on a line gives
$$
 1+p_{i-1}p_i=\frac{a+bp_{i-1}}{\alpha}+\frac{b-ap_i}{\beta}
              =X_i+Y_i.
$$
This calculation does not divide by the last coordinate of $P_i$.
The [polynomial check](check_ring.py) expands the homogeneous
identities over the integers in seven indeterminates. For $c,d,e$
as above, the two additional points on $F_i,F_{i-1}$ use
$a_{i+1}=e(1-b/c)$ and $b_{i-1}=(1-a/d)/e$.

We now deduce $u_i<u_{i+1}$ at **every** corner.

* For $p_{i-1}p_i\le0$ we have $u_i+v_i<X_i+Y_i\le1$.
* If both are positive then
  $a_{i-1}p_{i-1}<b_{i-1}$ by (1) at the previous corner.
  Thus $(1+a_{i-1})p_{i-1}<a_i$. At this corner
  $a_i p_i/b_i<1-Y_i<1-v_i=u_{i+1}$. Consequently
  $$ p_{i-1}p_i<\frac{u_{i+1} b_i}{1+a_{i-1}} . $$
  Substituting in $X_i=1-Y_i+p_{i-1}p_i$ gives
  $X_i<u_{i+1}(1+b_i/(1+a_{i-1}))$, as required.
* If both are negative, (1) at the next corner gives
  $(1+b_{i+1})(-p_i)<b_i$, and here
  $b_i(-p_{i-1})/a_i<1-X_i<1-u_i=v_{i-1}$.
  Thus $p_{i-1}p_i<v_{i-1}a_i/(1+b_{i+1})$.
  The same substitution in $Y_i$ gives $v_i<v_{i-1}$,
  again $u_i<u_{i+1}$.

The strict inequalities cannot hold cyclically. The [Lean proof](orchard_ring.lean)
clears denominators in (1), derives the strict increase over any
linearly ordered commutative ring and closes the four inequalities.
The two product signs are handled by orienting the corner in the
appropriate direction. The algebraic
identity test assumes the displayed incidences. The use of the
projective order and the derivation from real triangular stars are
mathematical steps outside that test.
