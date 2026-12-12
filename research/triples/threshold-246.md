# Paired exterior requests and the conditional threshold 246

The [entry theorem](orchard_246.lean) adds $246,247,248$ to the
[249 proof](threshold-249.md). It rules out the numerical alternatives
on the stated range, with the [real reduction](geometry-audit.md)
and the lower witness still required. We make changes in both local
accounts. The opposite systems of cuts are kept fixed. The
[243 extension](threshold-243.md) uses the same pairing at tighter prices.

## Prices

Use the [ordinary notation](threshold-255.md#the-stronger-ordinary-center-estimate)
and put $h=G-T$. In the six-direction account $H=2+p/2$ for
$18\le p\le27$. Use the ordinary bonus $\beta$, the single apex cost
$c$ and the double apex cost $2D-c$ per request as follows.

| Account | $h$ | $\beta$ | $c$ | debt $\eta=\beta/2-h$ at two G letters |
|---|---:|---:|---:|---:|
| Six directions | $r$ | $r+6$ | $D-9/2$ | $3-r/2$ |
| Nine-unit cover | $7/8$ | $19/8$ | $17/8$ | $5/16$ |

Keep $B=R-G+\beta/2$, $D=(3(R-G)+\beta)/4$,
$F=1+4G-3R-\beta$, $Q_0=1-R+G+T/2-\beta-F$ and $d=2Q_0+T-R$.
The ordinary center with $f\ge2$ failures needs at most
$$1-fR+\max(G,T/2+2\beta,4\beta)+fd\le F.$$
Indeed, if there is an untouched regular neighbor there are two
adjacent failures and at most two transfers to ordinary neighbors
with one failure. Even one such transfer forces an ordinary neighbor
next to the untouched one on a triangular sector. The untouched
neighbor then has at least two exceptional neighbors. All multiple
failures at regular vertices can still reserve $\beta/2$ per unused
side. The [endpoint checks](check_paired.py) also include the common
end of two paths and the extra claims below.

We first handle boundary requests. The special center $X$ has one
failed face and four regular neighbors. For a quadrilateral $XWYZ$
let the other three sectors be $XWA,XAB,XBZ$. Use the same names,
including type A for an end such as $W$ with one failure and three G
neighbors. The vertex called $A$ is distinct from this use of type A.
An end with just the request from $X$ has debt at most $\beta/2$ at
three G letters, $\eta$ at two, and zero otherwise.

If $Y$ is exceptional both $W,Z$ have at most two G letters. A lost
allowance at either $A,B$ or a missing G there saves at least
$h\ge2\eta$. Here and below an additional failure saves the allowance
because the regular vertex pays from its own failed sectors. Otherwise
at either debtor the two G letters are consecutive, as the adjacent
exceptional rays force four consecutive D letters. The full interior
neighbor proposes, so the pair accepts and costs at most $r$ even
with two arrivals. It saves $q-r=s\ge\eta$. Two boundary requests
at an end are dealt with first, by the
[original face rule](ends.md#fitting-the-requests).
There is no extra payment from high vertices in this version.

## The two middle letters at the opposite corner

We use a slight strengthening of the [pentagon obstruction](pentagon.md).
Suppose $Y$ is regular with one failed sector and both ends are A.
Suppose $A,B$ have no failure and all three exterior letters G.
Then the obstruction applies even if the middle neighbors $T_4,T_5$
of $Y$ are **only regular**.

Here are all the incidences needed for this relaxation. Both outer
apices $V_3,V_5$ at $Y$ are G by the A ends. The neighbors
$V_3,T_4,T_5,V_5$ occur consecutively at $Y$ and the three intervening
sectors are triangular. Each middle neighbor touches a G vertex,
hence is regular. At $T_4$ the rays to $Q_3,V_3,Y,T_5$ are consecutive,
since the exterior triangle on $T_4V_3$ exists by $V_3$ being G.
Thus $Q_3$ lies on $T_4T_5$. Likewise $P_5$ lies on that same line.
At $V_3,V_5$ all the outer triangles still exist. This proves all the
entries of the [outer table](pentagon.md#an-independent-outer-consistency-test).
In particular the triangles at the **other** four middle neighbors
$T_0,\ldots,T_3$ and at each $V_i$ give precisely the four equations
$E_0=E_1=E_2=E_3=0$. Neither of the two relaxed vertices is a center
of these equations. The [polynomial](check_pentagon.py) and
[determinant checks](audit_pentagon.py) apply without any changes.
Consequently in the two-A case the interior neighbors save at least $h$.

When $Y$ has several failures the unused sides suffice. With one
failure, a request along the edge opposite the debtor can only be an
apex request and forces at least four D letters, including an exceptional
neighbor. The allowance $T+c+\beta/2$ fits. Without a request at $Y$
the only cases needing attention are the split three-G case and four G.
Put $a_0=3/2$ for six directions and $a_0=0$ for the cover, and use
$$ C=3+3(H-2)/2+[{\rm cover}]+q+r/2+a_0 $$
for the split cost.

With both ends A the two-letter block accepts and
$C-q+r/2+\beta-h\le R$. With neither end A use $C+2\eta\le R$.
With just one A the only possible excess over $C+\beta/2\le R$
comes from the other end at two G letters. If the A end proposes to
the length-two block, $q-r/2$ suffices. Otherwise this A faces the
isolated G, so the two-G end, say $Z$, meets the length-two block.
If $B$ is deficient we have saved at least $h$. If $B$ is full, both
exterior apices at $Z$ are G. A missing middle letter has a D flank
as in the [singleton proof](threshold-252.md#unused-singleton-ends).
On the side of $B$ the same free end works. On the side of $Y$ we
can also use $(Y,v)$ at the shared G apex $v$. Indeed the block at
$Y$ has length two, with no arrival along $Z$ and none along the
isolated D at its other end. Its only flag is unproposed, and at
$v$ there is no rejection at $Y$. The neighbor beyond $v$ in this
block is G, so the same four-D and double-designation check applies.
This releases $2s\ge\eta$.

## Using both available ends

With four G at $Y$ use [the exterior slots](threshold-249.md#one-or-two-affected-blocks).
One block with at most one G or at least three affected blocks suffice.
For two adjacent affected blocks the same acceptance and four-D
arguments save at least $2(h+s)$ or $2(h+q-r/2-a_0)$ respectively.
Both are at least $\beta$. For two nonadjacent affected blocks a
single free end suffices, since $2h+2s\ge\beta$.

With just one affected block, write its letters $v,t,v'$ with $t$
D at the middle of vertex $w$. If both flanks at $t$ are D we have
two free ends, and neither G costs a consecutive-D reservation.
Otherwise, after a reflection, the order at $t$ is $v,w,v',g,b,e$
with $g$ G and $b,e$ D. Thus $t$ has only one failed sector, all
neighbors regular and one isolated D neighbor $w$. The free end on
the side of $v$ saves $2s$. At $v$ we have four consecutive D rays,
so the isolated G at $t$ needs no reservation. The remainder needed
is at most
$$ \beta-h-2s-(q-r-a_0)\le2s. $$
Consider obligations at $t$ as the opposite corner of another
special quadrilateral. With neither end A we have spent at most
$C-a_0+2\eta$ there. If just $b$ is A we have spent at most
$C-a_0-q+r/2+\beta/2+\eta$. Either leaves the required remainder.

If $e$ is A, then $(e,v)$ is also free. At $e$ the letter $v$ ends
a full block and the proposal to $t$ is rejected by the isolated
letter. The next edge at $v$ on the same support leads to $w$,
a D vertex. Thus there is no adjacent conflict using this end, and
the [free end rule](threshold-252.md#unused-singleton-ends) applies.
Here $t$ itself pays at most $C-a_0+\beta/2+\eta$ for one A, or
$C-a_0-q+r/2+\beta$ for two. This last check uses no saving from
another quadrilateral.

There is no repeated use of these ends. The adjacent D neighbor at
the end of the block identifies the recipient of the proposal or,
for the unproposed pair, the deficient neighbor $Z$. In the usual
case it is $w$ with its unique exceptional neighbor $X$. In the
extra case $(e,v)$ it is $t$ with no exceptional neighbor, whose
only isolated D is $w$. This also distinguishes the two sources of
payment. The two-singleton check at a common designation permits up
to two transfers as before.

## A single boundary request and a single apex request

In the six-direction count $U+B+c\le R$ as before. The cover has one
further issue. A corner $W$ with one failed sector, a special request
from $X$ on one side and an apex request from an ordinary $P$ on the
other side can have deficit
$$a=U+B+c-R=13/16.$$
The failed side opposite $P$ is $WY$, with $Y$ regular. A nonspecial
request already fits by $U+Q_0+c\le R$. A long face pays the deficit
from its own surplus. At an ordinary apex all four neighbors are
regular and there are no failures at the apex itself.

Consider the four sides around $P$. At least two exterior failures
are adjacent. If there are three or more, allow $a$ for each single
incident request from the ordinary center's own excess receipts.
There is no untouched neighbor then. With exactly two, write the
failed sides $WY,YR'$ in order. The single recipients are $W,R'$
and the common recipient $Y$ has two double requests from $P$. If
$W$ is on just one failure, this is the only possible position for
its request. At $Y$ the rays $W,P,R'$ are consecutive and the
failed sectors beside them are opposite.

We give all details of the simultaneous payment.

1. At any regular vertex of multiple failures allow $c+a$ even for
   a possible single request, and $2D-c$ per double request.
   At three or more failures the [mask check](check_paired.py)
   leaves $a$ for each possible double request. This pays the relevant
   single at the other endpoint. With exactly two opposite failures,
   one unused side leaves at least $4a$ even after its ordinary unused
   allowance. This pays all such claims at $Y$.
2. We may now assume that $Y$ has only those two failures and no
   unused side. Since $XWYZ$ is a special quadrilateral, the other
   neighbor $Z$ there is regular. A request at $Y$ along $YZ$ has
   to come from an ordinary apex $P'$ with no failure. The two
   triangular sectors there force the next ray $R$ to be the other
   regular neighbor of $P'$ across its second failed exterior side.
   The order at $Y$ is
   $$W,Z,P',R,R',P.$$
   Both double-apex payments are now in use.
3. Pair the possible debts on $W,R'$ through $P$ and those on $Z,R$
   through $P'$. An apex with three or more failed exterior sides
   already settled its own obligations. For exactly two adjacent
   failures, a single recipient can pay $a$ to its mate unless both
   have the special request. At multiple failures this follows from
   the allowance $c+a$. With one failure use $G+c+a\le R$ or
   $3+2(c+a)\le R$. On a quadrilateral opposite $Y$, the other two
   ends $R,R'$ are regular, so a boundary request at either can only
   be special. Indeed a requesting ordinary neighbor with one failure
   has both ends regular and no high neighbor. On a longer face the
   surplus covers even an extra $a$ at a mixed end. The transfer is
   specific to a single request at its ordinary apex, and a
   recipient with two apex requests has the allowance for both.
4. Suppose both opposite faces are special quadrilaterals with
   special centers $X,X'$. Their two interior neighbors on each
   side are denoted by $A,B$ and $A',B'$, respectively, choosing
   $A'$ next to $R'$ and $B'$ next to $R$. The order at $W$ makes
   $A,W,P$ collinear and the order at $P$ makes $W,P,R'$ collinear.
   Continuing at $R'$ gives five consecutive vertices
   $$A,W,P,R',A'.$$
   Similarly $B,Z,P',R,B'$ are consecutive. The two supports differ
   by the triangle at $A$ on the first side. If both $AB$ and
   $A'B'$ had exterior triangles, their exterior apices would be
   the same intersection of these supports, by the six-ray order at
   the regular endpoints. This would close the first support in six
   vertices. This is impossible since every support has at least 15.
   Thus two $G$ allowances are released at one special center,
   paying all four possible mixed deficits. This is the same
   [opposite-center argument](../../docs/descent/quadrilateral-1022.md#2-the-two-opposite-special-centers-cannot-both-be-extremal)
   with one extra vertex between the regular ends on each support.

Both special centers in the last case have only that failed face.
Its opposite vertex $Y$ has several failures, so this usage cannot
also enter the one-failure pentagon calculation. Every end of the
face receives an apex request as well as its special request, so
there is no single-boundary debt left on that face. The independent
[local replay](audit_stars.py) checks 47 choices of debt and pairing,
381 exterior masks, 168 intervening payments and the split costs.
It does not establish realizability or exhaustiveness of real incidences.

## Numerical verification

The cover gives $8R+2F=185/2$ and $4(8R+2F)+24R=685$, with deductions
368 at four and 765 at five. Thus for $Q=n-2[3\mid n]$,
$$ \overline{J_9}\le185Q/2-685-368t_4-75X. $$
The residual proof uses only $4\Phi\le360$ and $160\Phi\le75\binom{17}2$.
For six directions the coefficients are $19H-12$ and $142H-90$.
The off-conic allowance is 190 at $n=248,p=18$. The smallest margin
on rich lines is 2. The demand, with $\delta=n-Q$, is
$$ n^2-27n+194-(19n/2-71)p+(26+19p/2)\delta. $$
In particular $H_{18}=n^2-198n+1472+197\delta$.

Use [the same large-cubic argument](threshold-249.md#a-restriction-from-an-intermediate-overlap)
with the [new payments](orchard_augment.lean).
The effective price up to $k=54$ is $\lfloor(742Q-5480)/9\rfloor$,
where the numerator includes eight units for rounding up.
For $k\ge55$ the available amount is $2(741Q-5484)-k(m-k+1)$
in place of $2(755Q-5540)-k(m-k+1)$. Keep $M=133-k$.
The outer scan now allows $43\le k\le64$. The [kernel proof](orchard_density.lean)
has the same intermediate overlap ranges, two population bounds and
energy argument. Of 249 pairs of sizes in the new part, 118 satisfy
the uniform condition, 76 fail the price and 55 need the coset proof.
The [independent check](audit_augment.py) visits 10,780 losses and
54,250 outlier and hole counts. The [43 exceptional losses](audit_density.py)
give at least $17407/8$ spare, and the lower bounds on the original
and relaxed reinsertion margins are 4,937 and 355 respectively.

For $A\ge148$ use [the scaled direct proof](orchard_scale_cost.lean)
with $J_2=185Q-1370$ and the mixed coefficient $12/7$ through $x=42$.
All $151\le A\le160$ fail the price with minimum deficit $359/9$.
At $148\le A\le150$, the nine direct comparisons have slack at least
$26404201001/43785000$. Take reference $N=\max(n,247)$ and transfer
$18(247-4)=4374$ for the remaining comparisons. The
[11 new boxes](bands_scale.csv) have 30 rows. The
[per-integer report](every-scale-n.csv) has 28,296 size cases,
52,092 reserve checks and 2,553 positive quadratics in these three
sizes. The least positive demand is $13573/40$.

The [scale check](orchard_scale_checks.lean) evaluates the five
reference sizes separately to reduce memory use. The
[coverage proof](orchard_scale.lean) recombines them using the
checked membership of each box and of every integer in the range.
