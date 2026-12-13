# The double flag across a quadrilateral edge

Use the [two determinants](flanks.md#two-determinants-on-the-same-strip)
on five columns. This time the face behind the two flags may be
a quadrilateral. The argument uses the order on the real projective
supports in addition to the algebraic identity.

## The two exterior intersections cannot align

Let $W,Y,Z,X$ be the vertices of the face in order. Suppose $W,Y$
are regular and have this as their only failed sector. Let $V$ be
the exterior apex on $WY$. Suppose $V$ and the next neighbors $L,R$
beyond $V$ at $W,Y$ respectively are G. The two flags on $LV,VR$
with apices $W,Y$ have at least one double.

At $V$ the consecutive rays to $L,W,Y,R$ show that $L,V,R$ are
consecutive on a support. Set $v_1=L,v_2=V,v_3=R$ and include
the actual next columns $v_0,v_4$. Choose the first-row labels
$w_1=W,w_2=Y$. At $W$ the order is $X,Y,V,L,w_0,D$ and at $Y$
it is $Z,W,V,R,w_3,E$, up to reflection. Thus $D$ is opposite
$V$ at $W$, and $E$ opposite $V$ at $Y$. We have
$$
 U_2=WX\cap YZ,\qquad U_1=D,\qquad U_3=E .
$$
Indeed $WX$ is $r_1$ and $YZ$ is $q_3$. The three triangles at
$w_0$ beside $L,W$ give the consecutive neighbors $v_0,L,W,D$,
since the sector between $w_0,D$ at $W$ is triangular. The point
$w_0$ is regular since it touches $L$. Thus $D$ is on $r_0$ and
$q_2=WV$. Reflect to get $E$ on $q_4$ and $r_2=YV$.

Use the [convex square frame](ring.md#the-first-ring) taking $W,Y,Z,X$
to $(0,0),(1,0),(1,1),(0,1)$ on the indicated face segments.
The point $U_2$ is at infinity in the vertical direction.
The neighbors $L,R$ have coordinates $(0,-l),(1,-r)$ with
$l,r>0$. In fact the intersection at infinity with the opposite
side support cannot be strictly between consecutive vertices.
Nor can it equal $L$. The other two supports there lead to
$V,w_0$, neither on $YZ$. The support $YV$ differs from $YZ$
and $w_0$ is on $WY$ and distinct from $Y$. The same holds at $R$.

Now $V$ is in the open segment $LR$. Its complementary projective
arc meets the support $XZ$, possibly at infinity. This intersection
cannot be $V$, whose three supports are $VW,VY,LR$. Since $L,V,R$
are consecutive this excludes the complementary arc. In particular
$0<x(V)<1$ and $y(V)<0$. On the ray from $W$ away from $V$ one
meets the support $XZ$ at a **finite** point of strictly negative
abscissa. The very next vertex $D$ must occur no later than this
intersection, including the possibility of equality. Thus $x(D)<0$.
Similarly $x(E)>1$. The two finite points $D,E$ cannot be on a
common line through $U_2$.

If both opposite apices were G, the triangles there would make the
three $U'_i$ collinear, as in the [ordinary triangle proof](flanks.md#the-forced-double).
The [determinant identities](orchard_flanks.lean) would then make
$D,U_2,E$ collinear as well. This proves the claim even when one of
$X,Z$ is exceptional. All the claims about order in this argument
are geometric inputs to the numerical result.

## Proposals and disjointness

Use the credit $\epsilon$ of [216](relays.md#two-savings-in-the-interior)
when the two flags pair. A flank of a four-letter block facing
another such block, or a three-letter block, has the same
proposal as in the ordinary triangle case. A split with its
two-letter side here accepts from a full neighbor. Its other
end cannot get an offer from the isolated D ray. A regular D
neighbor isolated between two G letters could propose across this
edge only with three successive G on one side and another on
the other side. The D letter between these two groups would then
be isolated at the sender too. There would be no consecutive D,
all neighbors would be regular and all sectors triangular.

Keep the priority for an offer adjacent to the unique ordinary
neighbor at the two-letter recipient in the [ordinary application](flanks.md#how-much-is-free-at-the-shared-letter).
At a single failure with an ordinary neighbor on the failed
sector this selects the full sender beside that neighbor when
the other offer is across a missing flank. There is one different
tie used below. At a single failure with an ordinary apex on the
triangular side of a failed edge, select the sender on the other
boundary edge of the failure. This apex has no failure of its
own. The two tie rules have disjoint applications. In the second
case the four D neighbors are the sender, the other regular
boundary neighbor, the ordinary apex and
its other regular neighbor. In particular the ordinary vertex is
not on the failed sector at the two-letter recipient.

The same $\epsilon$ is available when neither of the two flags
has an offer at either end. For one double, at its designated
singleton end the unproposed two-letter pair makes no primary
claim. There is no rejection at that end either. The opposite end
at the internal letter still has at most one primary. With two
doubles the two unproposed flags use no primaries, so the same
$4-j$ bound works with $j$ counting both types of claim.

At a qualifying side the two apices and their edge identify
the face on the other side of the exterior triangle. This is
either the old triangle or the quadrilateral just used. For one
double the other end of the transverse singleton is internal as
in the first proof, and for two doubles at most one use occurs
on each side. The duplicate payment used at 216 is still taken
just once per common vertex.
