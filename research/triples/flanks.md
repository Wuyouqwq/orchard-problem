# An ordinary triangle forces a double flag

Use the [strip notation](../../docs/descent/one-sided-strips.md) in the real dual
arrangement. A G vertex has three supports, six regular neighbors
and six triangular sectors. An ordinary vertex has two supports.
We use just five consecutive columns. No cubic, irreducibility or
distinctness of hypothetical second rows is needed.

## Two determinants on the same strip

Let the columns on a support be $v_0,\ldots,v_4$, the middle three
G. The ends are regular. Label the two other supports there by
$q_i,r_i$ so that the first rows contain, respectively,
$$
 w_i=q_{i+1}\cap r_i,\qquad z_i=r_{i+1}\cap q_i
 \quad(0\le i\le3).
$$
Indeed the two edges on either side of an interior G column have
adjacent apices on each side. The edge between successive apices
continues through the next one on the same support by the three
triangles at that apex towards the central line. Call these rows
$A_+,A_-$. They are different since $w_1,z_2$ are on opposite
rays from $v_2$. Neither row contains a column. In fact the row
through an apex is its third support, different from both edges
joining it to the adjacent columns. Every column is beside some
apex. Each $q_i,r_i$ meets the central support just once.

For $1\le i\le3$ put
$$U_i=q_{i+1}\cap r_{i-1},\qquad U'_i=r_{i+1}\cap q_{i-1}.$$
Then the $U_i$ are collinear if and only if the $U'_i$ are.
Use homogeneous determinants, so no preliminary assumption about
the points being finite is needed.

Take the central support as the line at infinity. The two lines
at a column are now parallel. The first rows are not parallel to
any of these lines since they avoid the central columns.
If the first rows meet, take them as the axes $y=0,x=0$.
No column line passes through their intersection. Each line
contains a first-row apex, a regular point at which the other
row cannot be a fourth support. Normalise the equations to
$$
 q_i:\ \alpha_i x+b_i y=1,\qquad
 r_i:\ \alpha_i x+b_i y=k_i .
$$
All three coefficients are nonzero. The two first rows give
$\alpha_{i+1}=\alpha_i/k_i$ and $b_{i+1}=k_{i+1} b_i$.
Set $\alpha_5=\alpha_4/k_4$. The product $\alpha_{i+1}b_i$
is constant. Scale $y$ to make it one. With $a=\alpha_i$ and
$b=\alpha_{i+1}$ the homogeneous line vectors become
$Q(a,b)=(ab,1,-b)$ and $R(a,b)=(ab,1,-a)$.

If the rows are parallel use $y=0,1$. The lines at column $i$
meet the lower row at abscissas $a_i,a_{i+1}$ and the upper
one at $d_{i+1},d_i$ respectively. Parallelism gives
$a_i+d_i=a_{i+1}+d_{i+1}$. Shear parallel to the rows to make
this sum zero. Now $Q(a,b)=(1,a+b,-a)$ and $R(a,b)=(1,a+b,-b)$
for $a=a_i$, $b=a_{i+1}$.

In either chart, write $Q_i,R_i$ for the resulting vectors.
The [Lean identities](orchard_flanks.lean) are
$$
 \det_{1\le i\le3}(Q_{i+1}\times R_{i-1})
 =
 \det_{1\le i\le3}(R_{i+1}\times Q_{i-1}).
$$
They hold in every commutative ring. The
[coefficient audit](audit_flanks.py) also expands both sides
over the integers. This proves the collinearity assertion.

## The forced double

At a special ordinary center $X$ write the three triangles as
$XWA,XAB,XBZ$ in order, and the failed face between $Z,W$.
Use one of the edges $WA,AB,BZ$. Denote its ends by $w,a$,
choosing the order so that $a$ is an interior neighbor of $X$
with no failed sector. Suppose the exterior triangle on $wa$
has G apex $V$. At both $w,a$ require the next exterior letter
past $V$ to be G. Denote them by $L,R$ respectively. Thus at $V$
the order begins $L,w,a,R$ by the incident triangles.
There are two successive flags on the support $LVR$ with apices
$w,a$ on the same side. **At least one flag is double.**

To see this choose $v_1=L,v_2=V,v_3=R$ on that support and use
their actual outer neighbors as $v_0,v_4$. Take $w_1=w,w_2=a$.
Then $q_3$ is $aX$ and $r_1$ is $wX$ by the opposite rays at
$a,w$. In particular $U_2=X$. Write $b$ for the next neighbor
of $X$ beyond $a$ on this chain of triangles. Thus $b$ lies
on $r_1$, and $a,b$ lie on $r_2$ by the rays at $a$.

In fact $b=U_3$. The order at $a$ is $w,X,b,w_3,R,V$
up to reversal. The face on $ab$ opposite $X$ is triangular
by the condition on $a$. At $w_3$, regular since it touches
$R$, the four consecutive rays are to $b,a,R,v_4$ by the
three triangles. Thus $b$ lies on $q_4=w_3v_4$.
This part of the argument matters when the outer line is
itself an original support.

If neither flag were double, $z_1,z_2$ would both be G. The
[exterior triangles](../../docs/descent/one-sided-strips.md#a-strip-with-only-four-seed-rows)
at $z_1$ give the edge $U'_1 U'_2$ and those at $z_2$ give
$U'_2 U'_3$. They use the same third support at the regular
point $U'_2$. Hence the three $U_i$ would also be collinear.
But $U_2=X,U_3=b$ are different on $r_1$, while $U_1$ cannot
be there. Indeed $q_2\cap r_1=w$ already has three distinct
supports $q_2,r_1,A_+$ and $r_0$ is different from all of them.
This proves the assertion even if either end column is D.

## How much is free at the shared letter?

Use the two systems of [opposite cuts](six.md) and the
[primary rule](ends.md#discounts-on-all-proposals). Here apply
the lemma when both blocks have three G, or one has three and
the other a pair accepting from it. Require that the side
opposite $X$ at the edge $wa$ has the G vertex $V$ above.
The two flags form a single paired token. In a two-letter
block with two offers give priority to a sender adjacent in
the cyclic order of the recipient to its unique ordinary
neighbor, if there is just one such sender. Break any remaining
ties as before. In the applications with a pair the recipient
is $A$ or $B$. Its four D letters in order are the full sender,
$X$, the other regular neighbor of $X$ and a missing flank, or
the reverse. The last is regular since it touches a G middle.
Thus the priority selects the desired sender even with another
offer. A different accepted offer in a two-letter block does
not change its total arrival cost.

Let $s=(H-5)/4$ for six directions and $s=3/8$ for the cover.
We can recover **another** $3/2$ and $3/4$, respectively, in
the mean. The double gives an adjacent conflict using the other
flag, so a primary may be placed at that conflict.

* With one double take the order $L,w,a,R,c,d$ at $V$ with
  $c$ D and $d$ G, reflecting as necessary. The singleton
  $w,V,c$ has $2s$ at either end. At $(w,V)$ only the incident
  flag $LV$ can claim, since $w,a$ are paired here. This
  leaves $s$. At $c$ the three successive G letters $d,V,R$
  put $V$ inside the block. On $Vd$ there is no conflict at $V$,
  since the opposite apex is $L$ and the continuation beyond
  $V$ meets $a$ D. Thus at most one primary can use $(c,V)$.
  In a four-letter block no middle allowance takes this end.
  If the middle edge is $VR$ it is double and uses the
  [outer credits](threshold-240.md#a-double-on-the-middle-edge).
  If it is $Vd$ there is no conflict at this end. Thus there
  is another $s$ available. No common designation needs a
  second singleton here.
* With two doubles the two singletons have $8s$ in all.
  Only $L,R$ are G neighbors. At most four flag incidences
  can claim, and a paired token in the assertion uses at most
  one of its two incidences for a primary. For $j=1,2$ claims
  of the new kind at this vertex there are at most $4-j$
  primaries. Six directions allow another six in all for
  both other endpoints by the
  [common-designation rule](six.md#paying-the-first-two-types).
  The inequalities $8s-(4-j)s-6\ge3j/2$ and
  $8s-(4-j)s\ge3j/4$ hold in the respective accounts.

The flags determine their support, common vertex and apices,
and the opposite face at the edge of the two apices determines
$X$. At a single double only one side has two flags. Its
other end at $c$ is internal and cannot give this credit to
a second pair. With two doubles only the two indicated sides
can use the rule. In either case the G vertex has no four
consecutive D rays. The [free ends](threshold-252.md#unused-singleton-ends)
at a missing middle and the [additional transfers](opposite.md)
all require four consecutive D there. The sole use of the
middle of a four-letter block was excluded above.

This is an incidence lemma for the proposed real reduction.
Lean checks the determinant identities. It does not construct
the two pencils from a real arrangement.
