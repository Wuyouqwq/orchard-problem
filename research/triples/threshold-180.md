# Five columns, shared pivots and shifted triples at 180

[The entry theorem](orchard_180.lean) treats $180\le n\le191$ and
then invokes [192 onward](threshold-192.md). Its conclusion is conditional
on the numerical input from a real violation. The geometric reduction,
the label inequalities and the lower witness are discussed in the
[audit](geometry-audit.md). The two new counting arguments are local.
One restricts the degree of a chain by the sizes of the other two
sets of labels. The other counts light neighbors forced by a recognized
heavy triple, then bounds their number using shifted triples.

## Notation and preliminary cases

Write $F(n)=\lfloor n(n-3)/6\rfloor+1$, $\delta=2[3\mid n]$,
$Q=n-\delta$, $f=Q-4$. Assume more than $F(n)$ exact triples.
Let $e=f-D$ be the number of unordered defects, so $D\ge0$.
For a largest integral cubic $C$, write $I$ for its $m$ original
smooth points and put $k=n-m$. A singular original is exterior.
The entirely smooth case and the region $m\ge4k+14$ with $k>0$
are excluded by the [smooth](cubic.md) and [quarter](quarter.md)
arguments. In particular, whenever the path argument is needed,
there is an original **off** each integral cubic. An integral cubic
containing all originals has at most one singular original.

Use the [common five-column paths](five-count.md), including the
exception at a middle cut. Write $h_i$ for the recognized directions
less 18 per original retained path and six per failed join on the
curves using joins. Write $J_i$ for nine per such original path
plus the number of uncovered directions, counting both joined and
unjoined paths at this stage. The means satisfy
$$
 \bar h\ge H=n(n-1)-173Q+1268,\qquad
 \bar J_i\le J-82D,\quad J=82Q-601 .
$$
A heavy triple has two points in $I$, a light triple one. Write $B,l$
for **twice** the heavy and light triple counts, $L,O$ for **six times**
the pure internal and pure exterior triple counts. Let $g,g'$ count
ordered defects within the two parts and $z$ unordered defects across.
By the [cut identities](defect.md),
$$
\begin{aligned}
 g+g'+2z+2D&=2f,& B+l+z&=mk,& l+O+g'&=k(k-1),\\
 W&=3(g+g')/2+O+D,& K&=n^2-3mk-4-\delta,& L&=K-W.
\end{aligned}
$$
In particular $B=U+O+g'-z$ with $U=k(m-k+1)$. Put $A=U-f$.

## Through 114 smooth points

Use the [signed payments](five-count.md#signed-counts) and [one
incidence family](threshold-192.md#combining-the-prices-over-the-incidence-matrix)
of all integral cubics with at least 25 smooth originals. Keep all
of them up through the following values of $m$.

| $n$ | 180–181 | 182 | 183–185 | 186–191 |
|---|---:|---:|---:|---:|
| Last $m$ without removal | 51 | 55 | 59 | 62 |

For larger $m$ through 114 remove $C$ from the incidence sum.
Every other size is then at most $\min(m,\lfloor(J-mk)/(m-9)\rfloor)$
by the two coverage counts in the earlier proof. Use the same family
for all prices. A system reaching the mean may depend on the prices.

On a curve of size $a$ use all its $j$ chains. Put $w=\max(0,w_0-6b)$
for $w_0$ ordinary recognized directions and $b$ failed joins.
Write $c$ for all assigned directions before removal, and for assigned
mixed directions only in the removal case. Take $\lambda\in[0,11/20]$,
$p=18+9\lambda$.

* Without removal, sum $w-(p+\nu)j+\lambda c$ for $\nu\ge0$.
  Demand $H+\lambda(n(n-1)-J)-\nu J/9$.
* With removal, take $\mu\in[0,1]$. On each remaining curve put
  $T=Y+X+3v_o/2$ for the pure internal and exterior recognized
  directions and the count $v_o$ of pure exterior ends at exterior
  pivots. Sum $w-pj+\lambda c-\mu T$. Demand
  $H+\lambda(3mk-J-f)-\mu K$ less an upper bound on
  $(1-\mu)w_C-(p+4\mu)j_C$. Indeed $w_C+4j_C+\sum T\le K$
  by the [four-end argument](mixed.md#counting-end-positions).
  When $w_C=0$ drop $j_C$ in both comparisons.

As in [the earlier cost calculation](threshold-192.md#pricing-one-curve)
use $w\le\min(\rho_a j,18j+E_a)$ and $c\le(a-3)j$. Use
$c\le D_a$ without removal, with $D_a$ the [mesh diagonal](mesh.md).
Keep the old rates rounded up to at least nine and the old excesses.
For sizes from 98 we may lower the rate by taking the maximum of the
ordinary [rank and single-orbit fees](five_fees.csv) and the rates of
all possible complete pairs. The single-orbit bound 102 follows from
the zero-hole test below. If $w>0$, $w+4j\le D_a$, so we may also
cap $E_a$ by $\lfloor D_a(\rho_a-18)/(\rho_a+4)\rfloor$ at these sizes.

### The cost of a missing pivot

With removal let $i\le9$ and $s=a-i$ be the internal and exterior
sizes on a secondary cubic. Let $j_o$ count exterior chains. Put
$P=27(a-9)$. The mixed bounds are
$$
\begin{aligned}
 c &\le\min\{P,P-9(a-j),(a-3)(j-j_o)+18j_o\},\\
 T &\ge\max\{0,w-P,w-27j_o,(w-21j_o)/2,w-Pj/a\}.
\end{aligned}
$$
Indeed there are at most $is/2$ mixed triples by their cross pairs.
Each unused cross pair costs three units in $3is-c$. Each missing
pivot at a mixed triple costs two, covering its one or two cross
partners. Thus every point with no chain costs at least $i$ units,
including when both ends of an unused pair have no chain.
So $c\le3is-i(a-j)$ for $j\le a$. At $j\ge1$ this expression
increases on integer $0\le i\le9$ since $2a+j\ge51$. The case
$j=0$ follows directly.

At the exterior pivots every mixed column has an internal partner.
The end constraint with coefficient 21 is the
[earlier bound](threshold-192.md#pricing-one-curve). If $i',s'$ count
the distinct pivots used on recognized mixed triples, their contribution
is at most $3i's'$. Since $i'\le9$, $i'+s'\le\min(a,j)$,
this is at most $Pj/a$ and at most $27j_o$.

For $a\ge42$ the [linear prices](orchard_five_cost.lean) can also
split at $j=a$. Put $v=(1-\mu)\rho_a-18$. If $v\le9\lambda$, use
$$
 w-pj+\lambda c-\mu T
 \le (\lambda+\mu)P-9\lambda a+\max(va,-\mu P).
$$
Indeed use $c-9j\le P-9a$ and $w-T\le Pj/a$ up to $a$.
Above $a$ use $c,w-T\le P$. The resulting linear expressions
are largest at zero or at $a$.

### A graph on the chains of a short cubic

For $25\le a\le41$ draw an edge between two chains when both
pivots of an exact triple are assigned on them, with the two
assignments on this cubic. Count each pair of assigned pivots
once. This is a simple graph since a pivot pair determines its line.
An assignment always chooses a common occurrence for the two partners.
The [inward-ray argument](contacts.md#two-inward-rays) identifies
the step of both chains, including at ends. The common column identifies
the coset multiset and the runs. Thus edges stay within classes.

In a class with a recognized triple, other than a complete pair,
the [three sets of labels](labels.md) give a proper three-colouring
even at edges where the third pivot is unavailable. For an incomplete
list use its rank or cyclic position, for a split orbit the two parity
labels, and for a repeated run the order of the partners. Each test
reads the three positions at the actual column. It requires no
assignment at the third pivot. Only the recognition rows need the
extra distance and interior restrictions. A class without recognition
can always use the trivial degree bound and zero weight.

Suppose a class has $h$ chains, and a chain of degree at least $h-t$.
Its colour has at most $t$ members. Sort the colour sizes as
$r\le s\le b$, so $r\le t$. The [increasing chains](../../docs/descent/whole-triples.md#a-bound-for-the-circular-classes)
give at most $rs-\lfloor(r+s-b)_+^2/4\rfloor$ triples. Indeed one
label in each colour, subject to an integer equation, determines a
unique triple. Coefficients can be absorbed into the labels. With
$r$ fixed, the bound before rounding increases up to $s=b=(h-r)/2$.
This gives the two bounds on six times the class count
$$
 (h^2+3)/2,\qquad 3(2th-3t^2+1)/2\quad(3t\le h).
$$
At a complete pair use degree at most $h-1$ and the cyclic count.
Mark a class of maximum degree. Partition the other chains by size
with the unrestricted bounds. This yields joint upper bounds on
degree and $w$. Separately partition all chains for the whole-contact
count $u$, using [the padded bounds](contacts.md#labels-and-padding)
and the distance-one complete pairs.

Write $M$ for the sum of degrees at internal chains. Then
$$
 c\le\min\{18(a-9)+u/3,\ 9(a-9)+9j_o+M\}.
$$
A triple costs at most four unless all three pivots have assignments.
For the second inequality pay two per mixed triple, one per internal
partner of an assigned exterior pivot, and the coassigned degree
at each assigned internal pivot. This pays $2h'$ at a mixed triple
with $h'$ assignments, by the [sixteen local cases](check_five.py).

Set $j_i=j-j_o$, $t=(j_i-9)_+$, $b=\min(a-1,j-1-t)$ and
$d=\min(b,\text{maximum degree})$. Then
$$
 M\le j_i d-t(2d-b)_+ .
$$
There are at most $j-t$ distinct pivots. Chains at one pivot
have disjoint sets of neighboring pivots by single assignment,
so their degrees sum to at most $b$. For $q\ge2$ chains there,
$qd-b\ge(q-1)(2d-b)$ accounts for each repetition.

The [table generator](five_data.py) uses $1\le j<3(a-9)$ since
$\rho_a\le18$. Outside this range the signed price is nonpositive.
Round $w$ down to a multiple of six, $c$ down to an even count,
and the lower bound on $2T$ up to an integer. Raising $w$ to its
ceiling increases that lower bound by at most twice the increase
in $w$, so this is safe for $\mu\le1$. Keep triples of counts
$(18j-w,c-9j,2T)$ after dropping nonpositive or dominated prices.
The [independent check](audit_180.py) enumerates the colour sizes
and the increasing chains directly and checks domination.

The [bill](orchard_five_bill.lean) doubles the secondary units.
Use the same [incidence inequality and scalar comparison](threshold-192.md#combining-the-prices-over-the-incidence-matrix)
as before, with the new demands and individual bounds. The
[52 blocks](five_180.csv) have 420 closed intervals in all.
[Lean](orchard_five_exclude.lean) selects a covering block and
uses the same incidence matrix throughout it.

## From 115 smooth points to the quarter region

Join paths only on $C$. There let $j$ count chains and $w=w_0-6b$
without truncation. Assign each pure internal column on $C$ whenever
possible, preferring interiors. Let $v$ count unavailable directions,
$u$ the six directions of every whole contact on $C$, and $Y,X$ the
pure internal and exterior recognized directions on foreign paths.
Use the [contact inequalities](contacts.md#direction-counts) in the form
$$
 w+4j+Y\le L,\qquad L+2Y\le u+3v .
$$
No interior can also be assigned to another path at the same pivot.
In particular every ordinary recognition on $C$ contributes to $u$.

Keep original foreign paths, including unused and reducible ones.
For each let $i=0,1,2$ count its internal first rows. Use lower-case
path variables within their own sums. Count demands on the two
other pivots by the [adjacency test](threshold-192.md#adjacency-on-the-exterior-pencils).
At an interior both rays are available, including one leading to
an end. In that case the initial G vertex supplies the triangle and
regular neighbors. At an assigned end only the inward ray is required.
A recognized column is always interior.

* At an internal pivot let $a,r$ count assigned and recognized heavy
  columns. Set $u_I=8-i-a\ge0$ by Bézout. The number of demands
  satisfies $h_I\le i a+[i<2]\min(2,a-r)$.
* At an exterior pivot let $b,c$ count assigned heavy and light
  columns and $r,w'$ their recognized subcounts. Set $e_o=9-i-2b-c\ge0$.
  The demands here satisfy $h_O\le i c+[i<2]\min(2,c-w')$.
  Let $d$ count pure exterior ends on this path, whether assigned or
  not. Then $2\le b-r+c-w'+e_o+d$ and $2r+w'\le7-i+d$ since each
  other end uses at least one internal partner outside recognitions.
  The [four-end bound](mixed.md#counting-end-positions) gives
  $X+3\sum_O d/2\le O$.

Use $\sum_I,\sum_O$ over these two lists of paths and $j_I,j_O$
for their lengths. The recognized counts satisfy
$R=\sum_I r=2\sum_O r$, $S=\sum_O w'$. Take
$p_I=\sum_I h_I+2(B-\sum_I a)$ and
$p_O=\sum_O h_O+2(l-\sum_O c)$, including both possible demands
on uncovered columns. Thus $p_I\ge B-O$ and $p_I+p_O\ge2(B-O)$.
The [ray conditions](orchard_rays.lean) use the same three counts
of incidences at heavy vertices as at 192.

### Counting a shifted triple only once per sector

At an internal pivot with $i<2$ choose one exterior first row.
On the actual path, including unassigned ends, write $a',P,t$ for
the numbers of heavy, pure internal and light columns. Across the
$a'+P+t-1$ consecutive edges the chosen first row supplies the
same number of shifted triples. Each uses two central partners,
one from each side of that edge. They are exact triples because the
apex is adjacent to G. For a fixed first row the shifted pairs are
disjoint. At most $a'+2P$ use an internal partner. The others are pure
exterior. Thus
$$
 t\le 1+\lfloor u_I/2\rfloor+
   \#\{\text{pure exterior shifted triples on this row}\}.
$$
Here $2P\le8-i-a'\le u_I$. Over the entire list of paths the
last term sums to at most $O$. Indeed the triangle at its apex
specifies a sector there. The sector determines the opposite edge
and its support. In one system each edge belongs to at most one
original path. There are six sectors per pure exterior triple.

At a recognized heavy triple let $i_1,i_2,i_3$ be the numbers of
internal first rows at its two internal pivots and the exterior one.
At the first pivot the two adjacent columns have partner supports
given by one first row from each of the other pivots. Both rays
are available there. The two directions use different first rows.
At least $(2-i_2-i_3)_+$ neighbors are therefore light, and likewise
at pivot two. Count only at internal pivots with fewer than two
internal first rows. Dropping a pivot loses at most two. Each light
column is adjacent to at most two recognized heavy columns. It follows that
$$
\begin{aligned}
 q_I&=(2-i-2[i=2])r-2[i<2]\,(1+\lfloor u_I/2\rfloor),\\
 q_O&=-2ir,\qquad \sum_I q_I+\sum_O q_O\le2O .
\end{aligned}
$$
In the sum at the two internal pivots their indices exchange roles.
The check of all 27 index triples is in [the local tests](check_five.py).

### Combining the counts

Let $x$ count pure internal directions uncovered by any path.
Then $v\le x+\sum_I u_I$. For one system the signed count and
the cover bill satisfy
$$
\begin{aligned}
 h_i&\le w+Y+X+3(R+S)-18(j+j_I+j_O),\\
 J_i&\ge9(j+j_I+j_O)+2(f-D)+x\\
    &\quad+2(B-\sum_I a)+(B-2\sum_O b)+2(l-\sum_O c).
\end{aligned}
$$
The second estimate charges uncovered heavy columns on both lists
and uncovered light columns at exterior pivots.

Use $\lambda=4$ below $m=136$ and $\lambda=16/3$ otherwise.
Set $p=18+9\lambda$. For $(e_0,t_0,s_0,m_0,x_0)$ take respectively
$(12,3,10,9,1)/4$ or $(1988,1119,1642,2581,37)/588$.
The [path comparison](orchard_bridge_paths.lean) proves
$$
\begin{aligned}
 3r-p+\lambda u_I+2\lambda a
 &\le t_0(2a-h_I)+s_0r+x_0q_I,\\
 3w'-p+2\lambda(b+c)
 &\le e_0c+t_0(2c-h_O)-2s_0r+m_0d+x_0q_O .
\end{aligned}
$$
Put $\beta=2\lambda-e_0-2t_0$ and
$\gamma=2t_0+2x_0+2m_0/3$. These are $(7/2,7/2)$ or
$(341/98,6049/882)$, with $3\lambda-\beta-\gamma\ge\lambda$.
Summing cancels $s_0$ and gives
$$
 h_i-\lambda J_i\le w+Y-pj-\lambda v-2\lambda(f-D)
    -3\lambda B-\beta l+\gamma O .
$$
Select a system reaching at least $H-\lambda(J-82D)$ on the left.
The cut identities then give
$$
 H+\lambda(2f-J)+3\lambda A+\beta k(k-1)+\lambda W
 \le w+Y-pj-\lambda v . \tag{1}
$$

### Excluding the remaining losses

Choose $h=0$ for $k>44$. For $42\le k\le44$ take $h=92$ if $n\le182$
and $96$ otherwise. For smaller $k$ take
$h=\max(\lfloor(m+13)/2\rfloor,2k+9)$. Set
$$
 d_0=(h-1)(m-h+1)-1,\quad t=\max(0,d_0+1-m-A),\quad T=K-t .
$$
If $W\ge t$, the following expression must be nonpositive.
$$
\begin{aligned}
 P(j)={}&H-K+\lambda(2f-J)+3\lambda A+\beta k(k-1)
      +(1+\lambda)t+(22+9\lambda)j\\
 &+\tfrac{\lambda}{3}(T-u)_+
     +\left(T-4j-w-\tfrac12(u-T)_+\right)_+ .
\end{aligned}
$$
First use $t=W,T=L$. From $L+2Y\le u+3v$ the first
$(u-L)_+/2$ units of $Y$ can be free. Any additional unit costs
at least $2\lambda/3\ge1$ in (1), and $v$ also costs at least
$\lambda(L-u)_+/3$ in price units. Use $w+Y\le L-4j$.
Decreasing $t$ cannot increase the result since
$\lambda/3+3/2\le1+\lambda$.

Compute **two** upper bounds at the same $j$. For every nonpair
class use the square bound and the [fees](five_fees.csv)
$\min(\rho j,30j+E)$ at width $m$ for ordinary recognitions
and $m+4$ for whole contacts. Take the maximum with the corresponding
single-orbit model before imposing the square bound. A full orbit
with a triple is closed under completion. The zero-hole test
$a(n-a)-(n-a)^2-9a-3(n-a)+13>0$ holds for $103\le a\le155$,
so the circular widths are 102 and 108, respectively.
The [two allocation checks](five_labels.py) cover each label sum
and both parities in the [padded models](ranked.md). When a run
of length five calls for the separate rate nine, it is covered
by these fees too.

Partition chains by class. At most one complete pair is active by
[the empty gaps](contacts.md#one-active-complete-pair), using four
gaps and three middle points on each grid now. Allow every order
from 10 through $\lfloor m/2\rfloor$. With a pair present use
$m-6$ in place of $m$ for other classes. Round each bound down
to a multiple of six before summing. The two partitions for $u,w$
may be optimized separately. They bound the same actual paths.

The [158 support intervals](bridge_180.csv) use the upper bounds
at each right endpoint and the linear cost at the left. At fixed
bounds $P$ increases with $j$. Above the last interval the first
line alone is strictly positive. [Lean](orchard_bridge_scan.lean)
checks these tests and [eliminates](orchard_bridge_gap.lean)
$W\ge t$. The independent audit uses the exact bounds for each
individual $j$ through the first positive linear cost.

We are left with $W<t$, so $t>0$. The completion failures and
internal ordered defects satisfy
$$
 d\le m+A+W\le d_0,\quad
 g\le g_0=\min(2f,\lfloor2(d_0-m-A)/3\rfloor).
$$
For $M=m-h$ apply [the translation test](threshold-192.md#one-cutoff-for-the-remaining-translations)
with this $d_0,g_0,M$. At every $M<x<m-8$ at least one of
$x(m-x)\le d_0$ and $(x-2k-2)(m-x)\le g_0$ fails. Low translations
form a subgroup since $2M<m-8$. There are at most six outliers
since $7(m-9-\lfloor d_0/m\rfloor-k)>g_0$. Closure follows from
$d_0<(m-6)(m-12)$. With $s$ outliers, $u'=m-s$ retained points
and $\ell=k+s$, the earlier energy estimate gives
$$
 9r(u'-M)\le6(d_0-2s(u'-s))+4u'M .
$$
On this interval of hole counts the concave
[reinsertion margin](threshold-237.md#reinsertion)
$u'\ell-\ell^2-9u'-3\ell+13+r(2u'-2r-3\ell-3)$ is positive
at both ends. This finishes the last alternative.

## Verification scope

Run [the local verifier](verify_180.py) for this extension.
The [individual report](every-five-n.csv) covers 2,238 size cases.
There are 14,870 distinct positive scalar comparisons, or 40,743
counting each size separately. The [audit](audit_180.py) checks
69,936 chain counts, 9,492 intermediate losses and 65,446 hole
counts. The least uncompressed support margin is $851/21$ at
$(n,m,j)=(181,139,228)$. These checks use the earlier mesh bounds.
The two allocation passes share the proposed ceilings. None of the
external allocation or geometric inputs is supplied automatically
by the numerical Lean theorem.
