# The middle flag and two short runs at 240

The [entry theorem](orchard_240.lean) adds $240,241,242$.
It excludes the numerical alternatives assuming the
[geometric reduction](geometry-audit.md). Equality also needs the
realisation of the cyclic count. Write $\delta=2[3\mid n]$ and $Q=n-\delta$.
We use the same cuts in the two systems, with one tie convention below.

## A saving at every four-letter block

Keep the [six-direction reservations](six.md) with
$H=2+p/2$, $18\le p\le27$, and the [separate cover](five-cover.md)
with $H=9/2$. Use the [opposite system](credit.md) on span three.
There is no parity bonus at these sizes. At a regular D vertex $w$
with four G neighbors, name them in order $g_1,g_2,g_3,g_4$.
The two remaining letters are consecutive D. The middle flag
$g_2g_3$ is an unproposed single. We can subtract
$$
 \Delta=3/2\quad\text{for six directions},\qquad
 \Delta=3/8\quad\text{for the cover}
$$
from the averaged cost at **each** such vertex.

If the middle has no double and no adjacent conflict, its token is
unused. This cannot be on a wholly flagged skipped support. At an end
of the middle edge the next apex on its own side is G. A flag there
would have to be opposite and would give the conflict.

With an adjacent conflict at $v=g_2$ or $g_3$ we have a transverse
singleton with end $(w,v)$. At most one primary uses this end.
There is no rejection at $w$ and the middle flag never claims. No
secondary remains, so $s\ge\Delta$ is available. The
[external transfers](threshold-246.md#using-both-available-ends)
use an end letter of a block, whereas $v$ is internal to this block.
At $v$ the rays beside the ray to $w$ lead to G vertices, one on
each other support. Thus there is only one transverse singleton
and no common designation of a double here. Each end determines
the block and its unique middle.

### A double on the middle edge

Let $c$ be the opposite D apex. Then $g_1,g_2,c$ are consecutive on
one support. Likewise $g_4,g_3,c$ are consecutive on another. Put
one credit on each outer proposal as in the
[short-path argument](six.md#short-paths-fund-the-credits).
Account for these credits in the **sum** of the two systems.

In the cover charge $1/2$ per credit. A chosen cut of the corresponding
token has $c$ within three edges in the indicated direction. If the
subpath ends there it costs at most four out of $9/2$. If it ends at
an earlier cut it costs at most three and there can be two claims, one
from each end. A token with two credits points out in opposite
directions. For coincident cuts even two tokens at $9/2-1$ each
cover the cut, and an inactive token has $2r\ge1$ in the sum.
There is no wholly G support carrying an outer credit. The saving in
the mean is at least $1/2$ per middle.

For six directions these credits, worth three each before averaging,
previously paid for endpoints of the double. We show that half their
total is free. If a rejected single has a double and no other conflict,
cut at its rejecting end. In particular the outer proposal at $g_1g_2$
then cuts at $g_1$. With an adjacent conflict on this edge it must also
be at $g_1$, since the next vertex beyond $g_2$ is D. A pair containing
the proposal cuts at $g_1$ or one position farther away from $g_2$.

* For an active outer token consider the system choosing its side.
  No other token of that side can cut at $g_2$. Its only incident
  flag on that side of this support is $g_1g_2$. Hence $g_2$ is
  interior to a skipped path ending at $c$, of length at most four.
  The original short-path estimate already pays three for this
  interior vertex after the credits have been subtracted.
* For an inactive outer token with two credits there is a D beyond
  each end of the token. The run has at most three G vertices.
  The original base payment pays all three in each system in which
  they are interior. In particular $g_2$ is internal in the system
  on the side of this inactive flag.
* An inactive outer token with just this credit has $2r-3\ge3$
  left after paying the credit. This amount is used at most once.

Apply the reflected argument at $g_3$. For $d=1,2$ middle flags on
this double at most $d$ endpoints have no singleton. Indeed a
nonmiddle flag on the other side designates at least one endpoint.
The $2d$ credits supply $6d$ in the sum. Assign an endpoint needing
payment to just one incident double. Each assigned endpoint now
needs at most three of the six usual units, by the skipped payment
in one system or the spare of a singly credited inactive token.
The assignments use different interior vertices on a shared path.
Every singly credited token has just one possible beneficiary.
At least $3d$ remains, giving the stated saving. This retains the
original allowance on a short path and takes nothing from a retained
interior or the opposite-system payment for a span-three cut.

## Rechecking the ordinary centers

Use the [paired request proof](threshold-246.md). Replace $R$ there
by $R-\Delta$, using the new $R$ from now on. Keep the three prices
$G,T,U$ and write $h=G-T$, $\eta=\beta/2-h$. With
$P=R-G$ take
$$ B=P+\beta/2,\quad D=(3P+\beta)/4,\quad F=1+4G-3R-\beta. $$
For the six-direction count put
$$
 \beta=r+6,\qquad c=\beta/2,\qquad
 Q_0=1-R+G+T/2-\beta-F+3/4,\qquad d=2Q_0+T-R+3/2 .
$$
Increasing $Q_0$ or $d$ here only increases the assigned allowance.
For the cover the constants are
$$
 R=51/4,\quad\beta=5/2,\quad B=43/8,\quad c=35/16,\quad
 Q_0=7/2,\quad d=2Q_0+T-R,\quad U+B+c-R=15/16 .
$$
In both accounts the double rate per request is $2D-c$.
All mixed payments use the same two ordinary apices as at 246.
The [integer mask test](check_paired.py) includes all 3,648 choices
with two or more failed sectors in each account. In particular
a corner with no exceptional neighbor in this test is charged
the entire new $R$. Here are the changes for one failed sector.

Write $XWYZ$ for the special quadrilateral as before, with $A,B$
the interior neighbors of $X$ beside $W,Z$. An A end means a
regular corner with one failure, three G neighbors and a special
request. Retain the payments at the opposite corner $Y$ with four G
neighbors, a request on the other side, or at most two G neighbors.
For three consecutive G the price $G$ covers the corner itself.
Two A ends would force both exterior flanks G, impossible for
three consecutive G among the four exterior positions. Use
$G+\beta/2+\eta\le R$.

For split three G use the [split price](threshold-246.md#the-two-middle-letters-at-the-opposite-corner)
$C$. Neither end A costs at most $C+2\eta$, two A at most
$C-q+r/2+\beta-h$ by acceptance and the pentagon obstruction.
With just one A facing the pair the bound is
$C-q+r/2+\beta/2+\eta$. These all fit. With A facing the isolated
letter and the pair on the side of $Z$, we need
$$ C+\beta/2+\eta-\min(h,2s)\le R. $$
The saving here is required even in checking the debt at the A end.
If $Z$ has multiple failures the unused side toward the G apex releases
$\beta/2$. If $Z$ has at most one G it saves $G-U\ge\beta$ relative
to the A price. Otherwise $Z$ has two G and just its special request.
Indeed the G flank at this edge prevents an apex request. If $B$ is
deficient we save $h$. If $B$ is full the two G at $Z$ are its
exterior flanks. Its missing middle gives a free end either at $B$
or on the side of $Y$ by the same [singleton argument](threshold-252.md#unused-singleton-ends).
The length-two block at $Y$ receives no proposal from $Z$ or from
its isolated D neighbor. This releases $2s$.

Finally check an intervening split vertex $t$ in the
[one affected block](threshold-246.md#using-both-available-ends).
Take the order $v,w,v',g,b,e$ there. The isolated letter $v$
has four consecutive D neighbors and needs no reservation.
Write $a_0=3/2$ for six directions and zero for the cover.
After the first free end the amount missing is at most
$$ L_0=\beta-h-2s-(q-r-a_0)\le2s . $$
With no debt at another special face, $C-a_0+L_0\le R$.
Otherwise $b,e$ are its two ends. If $e$ is A use the second
free end $(e,v)$ for $L_0$. The split rule just proved pays the
other face independently. A saving on the pair side there concerns
$b$, never $(e,v)$. If $e$ is not A it cannot propose toward $t$.
A proposing end would need three G, hence its only D neighbors
would be the special center, its interior neighbor and $t$.
Both sectors at the special center on that edge are fixed,
and another failure would use a G ray. This would make the end A.
There is no arrival from $w$ either, since it is an isolated D ray.
The isolated letter thus costs zero. For neither end A or just $b$
of type A, respectively, the bounds including $L_0$ are
$$ C-a_0-r/2+2\eta+L_0,\qquad C-a_0-q+\beta/2+\eta+L_0 . $$
Both fit $R$. The [local replay](audit_stars.py) checks the
obligations in both systems. The end identification and disjointness
checks in the paired request proof still apply.

## Prices

The cover gives
$$ \overline{J_9}\le183Q/2-672-372t_4-75X . $$
The deductions at four and five are $372$ and $3061/4$.
For six directions $8R+2F=19H-15$ and $4(8R+2F)+24R=142H-138$.
With the old allowance through 248 the minimum rich-line margin
is 32. Thus the required excess is
$$ n^2-24n+146-(19n/2-71)p+(23+19p/2)\delta, $$
in particular $H_{18}=n^2-195n+1424+194\delta$.

## Smooth sizes at least 161

Write $m=n-k$. Use the [augmented proof](augmented.md), including
the uniform branch and $1\le k\le3$ as before. For $k\le54$ the
effective integer price is $\lceil(734Q-5384)/9\rceil$.
For $k\ge55$ the available amount is $2(733Q-5380)-k(m-k+1)$.
For the remaining low-loss test use
$$
 (M,f)=
 \begin{cases}(131-k,5)& k\le54,\\ (129-k,6)& k\ge55.\end{cases}
$$
Here $f$ bounds the number of outliers. Of 231 pairs with $k\ge4$,
102 meet the uniform condition, 56 fail the price test and 73
remain. Write $D$ for the upper bound on failures and $g$ for the
bound on internal nontriple pairs as in the
[scan](orchard_augment.lean). Among $M<x<m-8$ with $y=m-x$, 253
losses survive $xy\le D$ and $(x-2k-2)y\le g$. In these cases
$$
 179\le m\le188,\quad 53\le k\le62,\quad 53\le y\le75,\quad
 \max(2y,m-\lceil y/2\rceil)\le154,
$$
$$
 4D+1200<m^2,\qquad M\le78,\qquad D<(M+1)(m-M-1).
$$

### Two incomplete runs

Use the [classification at 249](threshold-249.md#incomplete-classes).
A single run still has length at most 160. Otherwise its step
generates only low losses by the same two inequalities
$D<(M+1)(m-M-1)$ and $2M+1<161$. The coset with $u_0\ge161$
retained points and $s=m-u_0$ outsiders must be closed since
$u_0(u_0-s)>D$. The exceptional translation forces $2s\ge y$,
and $s(u_0-s-k-1)>g$. The [population check](audit_density.py)
tests these inequalities directly. The complete models have
rate at most $\max(409,3\cdot154-33)/5<86$ per path.

For an incomplete class of $j$ paths and $u$ directions we have
$2u\le j^2+3$. Define
$$
 C=\lceil 2(m-7)^2/3\rceil,\qquad C_2=\lfloor(3(m-20)^2+12)/4\rfloor.
$$
Apart from a complete orbit with two separate incomplete runs,
$u\le C_2\le C$.

* For all incomplete orbits the previous three bounds are
  $(m^2+3)/2$, $3(m-7)^2/5+3$ and $\lceil3\cdot152^2/4\rceil$.
  All fit $C_2$.
* For $P,Q',Q'$ with one complete orbit and populations $p,q$
  put $s=m-p-q$. Outside the involution case the ordered failures
  give $4D\ge m^2+3(q-p+s)^2-12s^2$. Hence $s\ge11$.
  In the involution case either $2s\ge y$ or
  $2\min(p,q)\le y$, so $s\ge11$ or $\min(p,q)\le37$.
  If $Q'$ is full, use $u\le 3(p-2)(q-7)+3$ with $p<q$.
  For $s\ge11$, $(p-2)+(q-7)\le m-20$. For $p\le37$ the
  product is at most $35(m-44)$. If $P$ is full with one
  repeated incomplete run, use $u\le3(q-5)(q-6)$ with
  $q\le\max(37,\lfloor(m-12)/2\rfloor)$. These fit $C_2$.

For the remaining model let the two lengths be $a\le b$.
We have $a+2b+1\le m$ and $u\le6(a-2)(b-2)\le C$.
There are $l\le a+b-4\le 2(m-7)/3$ different entries in the two
runs, so $l\le120$. The entry on the complete orbit is the
[literal integer sum](labels.md#4-a-complete-coset-and-two-separate-incomplete-runs)
of the other two ranks. There are at most $j-l$ such sums.
Partition the rectangle of the two entry sets into increasing
chains of lengths $l-1,l-3,\ldots$, peeling a bottom row and a side
column at each step. Each contributes at most $j-l$ rows.
Extending this list of chains to the balanced split gives
$$
 4u\le6(l^2-(2l-j)_+^2+3).
$$
For $j\ge172$ this implies $u\le98j$. For $2l>j$ use
$16(l^2-(2l-j)^2)=8jl+l^2-(7l-4j)^2$.
For $j<172$ the quadratic bound already fits $C_2$.

### Combining the classes

Let $b$ now denote the total number of paths and $M_0$ the total
direction count before the exception deduction. Put
$\Gamma=15000+135\max(0,m-181)$. For $b\le272$ we have
$$ M_0\le86b\quad\text{or}\quad M_0\le\Gamma+30b . $$
Indeed any class above $86j$ has $172\le j\le b$ and contributes
at most
$$ B_j=\min(\lfloor(j^2+3)/2\rfloor,C,\max(C_2,98j)). $$
The other classes contribute at most $2(b-j)^2/3$ collectively.
The [kernel test](orchard_density.lean) uses the two endpoints of
$0\le b-j\le272-j$ to check
$$
 3B_j-90j+\max(0,2(272-j)^2-90(272-j))\le3\Gamma.
$$
Use $U=k(m-k+1)$, $T=\max(xy-m,U+\max(0,(x-2k-2)y))$,
$L=m(m-1)-T$ and $P=5(2(733Q-5380)-U)-80mk-85T$.
Keeping the internal nontriples separate also for $k=53,54$ gives
$720b+72\nu+85(S-T)\le P$ and $L\le M_0+8b+3\nu+S-T$.
The scan verifies
$$ P<273\cdot720,\qquad94P<720L,\qquad38P+720\Gamma<720L. $$
These exclude both alternatives. The independent partition
calculation uses actual populations and chain lengths with minimum
slack $8263/12$.

With no intermediate overlap, apply the
[energy estimate](threshold-249.md#from-low-loss-to-few-holes).
The scan checks $g<(f+1)(m-8-\lfloor D/m\rfloor-k-1)$.
There are at most $f$ outliers and at most
$V=\lfloor(6D+4mM)/(9(m-f-M))\rfloor$ holes. Keep the loss
$6\min(0,n-4k-6)$ and use $2m-3k-3-5f-2V$ for the endpoint
coefficient of $V$. The [direct calculation](audit_augment.py)
visits 14,039 translation losses and 64,911 outlier and hole pairs.
The energy comparison retains 44,174 pairs. The original and relaxed
reinsertion margins are at least 4,217 and 57.

## Smaller smooth sizes

Use the [two-system comparison](threshold-243.md#the-smooth-sizes-143-through-150)
with $J_2=183Q-1344$ and the new $H_{18}$. All $150\le A\le160$
fail the price with deficit at least $6297/139$. For $143\le A\le149$
and $x\le42$ keep the single-class test. The
[direct verification](check_mesh_range.py) gives margin at least
$401/266$. The first removed size is still 86. The conic endpoints
$87,112$ give 123 and at least 1,198 in the first comparison.
The other [incidence bounds](threshold-243.md#the-remaining-sizes)
continue to hold with $k\le156$ at the first removal.

Transfer $21(241-4)-36=4941$ at reference 241. The
[15 new boxes](bands_scale.csv) have 34 rows. The
[per-size audit](every-scale-n.csv) checks 29,058 size cases,
54,756 reserves and 2,541 positive quadratic comparisons. The
least positive demand is $711/8$. The [coverage proof](orchard_scale.lean)
checks these references together with the previous ones.
