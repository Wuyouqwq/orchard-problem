# Signed defect graphs for real orchards

These are necessary conditions on **each** finite noncollinear set of real
projective points, in **every** affine chart missing the points at infinity.
They do not depend on a large-size reduction. They do not by themselves
exclude a new value of $n$. The goal is to constrain which sparse graphs
can actually be drawn on an orchard.

## Two graphs on the same vertices

Write $t_r$ for the number of lines with exactly $r$ points, $T=t_3$,
$g=\gcd(n,3)$, $F=(n(n-3)+2g)/6$ and $h=T-F$.
The **defect graph** $D$ joins the pairs that are not on exact triples.
An ordinary line gives one edge. A line with $r\ge4$ gives a clique.
These cliques have disjoint edge sets. Thus
$$
 |E(D)|=n-g-3h,\qquad d_D(v)=n-1-2t_3(v).
$$
In particular a counterexample needs at least $g+3h$ tree components
(counting an isolated vertex as a tree). In fact the number of tree
components is $g+3h+\sum_C(|E_C|-|C|)$ where the sum is over components
with more edges than vertices. For odd $n$ these trees must be isolated
vertices and every line through any one of them has exactly three points.
For even $n$ every degree is odd, so there are at least $n/2+g+3h$
leaves, and every component has even size. Each leaf has at least
$g+3h-1$ all-leaf triples, since it has $(n-2)/2$ triples and each nonleaf
can occupy at most one.

The **reduced graph** $R$ uses the affine order on each spanned line.
On a line with $2k$ points take the $k$ consecutive pairs
$(1,2),(3,4),\ldots,(2k-1,2k)$. Use no edges on odd lines. In particular
$R=D$ if no four points are collinear. Its vertex degrees still have
parity $n-1$. An edge has no other vertex in its relative interior.
The reduction on a rich line can depend on the chart.

For planar points $[a,b,c]$ denotes the sign of the determinant of
$(b-a,c-a)$. For an edge $e=ab$ on line $l$ set
$$
 w_{ab}=\prod_{p\notin l}[a,b,p].
$$
For even $n$ this is unchanged under endpoint exchange. For odd $n$ it
changes sign, so it defines a direction by choosing $ab$ with $w_{ab}=1$.

## Even order. Half-planes, components and crossings

For even $n$ put $b_i=\sum_{e\ni i}w_e$, $B=\sum_i(b_i^2-1)/8$.
Each $b_i$ is odd, hence $B$ is a nonnegative integer. Count unordered
pairs of edges with a proper interior crossing. Count a concurrence of
several segments by pairs. Let $\Delta$ be the number of opposite-sign
crossings **minus** the number of equal-sign crossings, and put
$$
 \rho=\sum_{r\ge4}\binom{\lceil r/2\rceil}{2}t_r.
$$
The identities below separate the number of exact triples from the
penalty paid by rich lines.

**Global formula.**
$$
 \boxed{ T+\rho=\frac{n(n-2)}8+\Delta-B. } \tag{1}
$$
Equivalently, $h=\Delta-B-\rho-(n(n-6)+8g)/24$.
The expression $\Delta-B$ is chart independent, even when the chosen
pairs on a rich line change. Thus to prove the proposed upper bound it
would suffice to find one chart with
$\Delta\le B+\rho+(n(n-6)+8g)/24$.

**Half-plane formula.** For every open half-plane $U$ with boundary
avoiding the set, the sum of $w_e$ over edges of $R$ with exactly one
endpoint in $U$ is $|U\cap P|\bmod 2$, as an integer in $\{0,1\}$.

**Component formula.** For a union $A$ of components of $R$, let
$\Delta_A$ count only crossings between an edge in $A$ and one in its
complement, using the same signs. On an odd line $l$, mark its points
$+1,-1,+1,\ldots,+1$ in order and let $d_l$ be the sum of the marks in
$A$. Then
$$
 \boxed{4\Delta_A=\sum_{l\text{ odd}}d_l(d_l-1)\ \ge0.} \tag{2}
$$
For double and triple lines only, this gives
$2\Delta_A=\#\{abc:b\text{ between }a,c,\ a,c\text{ in one part and }b
\text{ in the other}\}$, with each triple counted once. The count is
even. In particular an isolated edge whose endpoints occur as middle
points on a total of $m$ triples needs a crossing excess of exactly $m/2$.
If a component cut has no crossing, no triple can have that middle
pattern. These restrictions survive deletion tests.

### Proof of the local sign rule

For a vector $u$ outside the exceptional directions through $i$ put
$$
 p_i(u)=\prod_{j\ne i}\operatorname{sgn}\det(j-i,u),\qquad
 r_i(u)=\sum_{ij\in R}w_{ij}\operatorname{sgn}\det(j-i,u).
$$
On traversing a direction of an odd line both functions have zero jump.
At the positive direction of an even line, let $i$ have rank $s$ on it.
The factors off the line multiply to $w_l$ because their number is even.
Those on the line give $(-1)^{s-1}$ times the sign of the small turn.
This is exactly the changing summand of $r_i$ since the consecutive
partner of $i$ lies ahead for odd $s$ and behind for even $s$.
The opposite direction has the same jump comparison. Their difference
is constant and odd under $u\mapsto-u$, hence zero.

Order the points by increasing projection $i\mapsto\det(i,u)$ for
generic $u$. At rank $s$ exactly $s-1$ factors are negative.
Sum $p_i=r_i$
over a prefix. Internal contributions cancel, and each boundary edge
contributes its weight, proving the half-plane formula. A small
perturbation preserves the subset when there are projection ties.

Write $R_{ij}=r_i(j-i)$, using zero for a zero determinant, including
$R_{ii}=0$. Average the two one-sided limits. On an even line both
entries for a pair are zero. On an odd line $l$ and $i\ne j$,
$$
 R_{ij}R_{ji}=-a_i^l a_j^l,\qquad
 a_i^l=(-1)^{\operatorname{rank}_l(i)-1}.
$$
Indeed the off-line factors at $i$ and $j$ differ in sign because
$n-|l|$ is odd and the directions are opposite. The factors on the
line supply the two alternating marks.

### Proof by a bilinear identity

Choose an auxiliary order $a,b$ for every edge $e$ and write
$H_e(i)=[a,b,i]$. For functions $x,y$ on the vertices put
$J_x(f,e)=x_a H_f(a)-x_b H_f(b)$. Expanding
$\sum_{i,j}x_i y_j R_{ij}R_{ji}$ in two ways gives
$$
 \sum_{e,f}w_e w_f J_x(f,e)J_y(e,f)
 =
 \sum_{l\text{ odd}}\left(\sum_{i\in l}x_i y_i-
   \Big(\sum_{i\in l}a_i^l x_i\Big)\Big(\sum_{j\in l}a_j^l y_j\Big)\right).
 \tag{3}
$$
Indeed $R_{ij}=\sum_{e=ab}w_e(1_{i=a}-1_{i=b})H_e(j)$, and the
subtraction on the right removes the missing diagonal. All sums over
edge pairs in (3) are ordered.

For $x=y=1$ the sign product of the two jumps is zero on the diagonal,
$-1$ for distinct edges with a shared endpoint, $-4$ for proper crossings
and zero otherwise. To see the latter cases, two crossing segments see
opposite side changes of magnitude two. If an endpoint lies on the
other supporting line but outside the segment, the reverse side change
is zero. Two consecutive chosen pairs on the same line also give zero.
The two incident edges in the common-endpoint case are noncollinear.
The contribution of all shared endpoints is $2|E(R)|-\sum_i b_i^2$,
so (3) gives
$$
 8\Delta=\sum_{l\text{ odd}}(|l|-1)-2|E(R)|+\sum_i b_i^2 .
$$
Add $\sum_l |l|(|l|-1)=n(n-1)$ to the first two terms. A line of
size $r$ then contributes $8\binom{\lceil r/2\rceil}{2}$. This gives (1).
For $x=1_A,y=1-x$ only ordered pairs from $A$ to its complement can
contribute on the left, with no common endpoint. The marks on every
odd line sum to one, giving (2).

The symmetric expression (3) is specific to these straight segments and
the local sign rule. The [cycle pairing in the crossing-number preprint,
Section 2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-crossing-number-of-complete-graphs-September-23-2026/build/main.tex#L182-L236)
is skew-symmetric and has a different endpoint correction. We use no
crossing-number bound from that paper.

## Odd order. Deletion and winding number

For any point $q$ let $d_{\rm ev}(q)$ count its partners on even
lines, with a line of size $r$ contributing $r-1$. This count is even.
Compute the signs and segments **afresh** on the even set after deleting
$q$. With subscripts for these new quantities,
$$
 \boxed{\Delta_q-B_q=T+\rho-\frac{n^2-1}{8}+\frac{d_{\rm ev}(q)}2.} \tag{4}
$$
In fact $\Phi(r)=\binom{\lceil r/2\rceil}{2}$ drops by $(r-1)/2$
when a point is removed from an odd line and by zero on an even line.
Sum over the lines through $q$ and apply (1) at $n-1$. The convention
$\Phi(1)=0$ covers vanished two-point lines.

There is also a rule requiring no deletion. Orient the reduced graph
as above. Each vertex has equal indegree and outdegree. For a point $q$
on **no even line**, count the lines through $q$ on which there are
odd numbers of other points on both sides of $q$ and call the count $M_q$.
For a saturated point of $D$ this counts exactly its middle triples.
With counterclockwise turns positive, the winding number of the directed
segments about $q$ satisfies
$$
 \boxed{W(q)=(-1)^{M_q}\lfloor M_q/2\rfloor.} \tag{5}
$$
In particular $M_q\ge2$ requires a directed circuit of nonzero winding
around $q$. Isolated vertices in the same component of the complement
of the drawn segments have the same winding. If this common winding is
nonzero they have the same $M_q$.

**Proof.** For a position $x$ off all spanned lines define
$P_i(x)=\prod_{j\ne i}[i,j,x]$ and $S(x)=\sum_i P_i(x)$.
Far out on any generic ray the ordered projections give $S=1$.
There is no jump across an odd line. Direct an even line temporarily
from left to right and put $w=\prod_{p\notin l}[a,b,p]$ with $a,b$ in
that order. When $x$ crosses this line from right side to left side
(below to above), away from its vertices and the other spanned lines,
the jump for its vertex at rank $s$ is
$$
 -2w(-1)^{s-1}\operatorname{sgn}(x_{\parallel}-i_{\parallel}).
$$
The minus sign is from the odd number of factors off this line. On a
small counterclockwise circle around $i$ its two jumps on this line
are both $-2w(-1)^{s-1}$. Summing over the circle gives flow balance.
Summing instead over $i$ on the line gives $-4w$ in a chosen pair
interval and zero in the other intervals. This is $-4$ times the
jump of the winding number of the oriented graph. A generic path
from the exterior therefore gives $S(x)=1-4W(x)$.

At a point $q$ on no even line take the limit. The value
$P_q=(-1)^{M_q}$ is constant. On each line through $q$ the $P_i$
alternate with rank, since the number off the line is even. Summing
over the line, the points other than $q$ contribute zero if $q$ has
odd rank and $-2P_q$ if it has even rank. Thus
$1-4W(q)=P_q(1-2M_q)$, proving (5).

## Finite targets and scope of checks

| Size | Test | Necessary conclusion |
|---|---|---|
| 19 | 52 triples and no four collinear, delete a saturated point | $\Delta_q-B_q=7$ |
| 20 | 58 triples | $\Delta-B=13+\rho$, so at least 14 if there is a four-point line |
| 21 | 65 or 66 triples, no four collinear | $\Delta_q-B_q=10$ or $11$ respectively at **every** saturated deletion |
| 22 | 71, 72 or 73 triples | $\Delta-B=16+\rho,17+\rho,18+\rho$ respectively |

In Lean 4.36.0 with Std, [the incidence calculation](orchard_defect.lean)
proves (3) from the local entry rules and ordered-pair coverage in
`Layout`. The [segment calculation](orchard_defect_cross.lean)
uses endpoint position cases, signs and odd balances in `Straight`
and proves the global and component crossing identities. The
[count calculation](orchard_defect_counts.lean) proves (1) and (4),
including the size and deletion arithmetic. It checks the last integer
step of (5). Its additional inputs are parity and the matched edge count
in `Sizes` and, for (4), the sizes after deletion and coverage through
the removed point. The straight-line geometry, sign jumps, orientation,
winding-number argument and the passage from actual point sets to the
Lean hypotheses are mathematical arguments above. This is not a
complete Lean formalization of Euclidean geometry.

The [even test](check_defect.py) checks 56 fixed charts. The
[odd test](check_defect_odd.py) checks 39 charts and 633 deletions.
The latter includes the [19-point realization](../../docs/derivations.tex)
over a real cubic field. It isolates the root in $(1,2)$ by rational
arithmetic, checks all determinant signs and compares the incidences
with all 46 cyclic triples and six additional triples. In one chart
the six saturated points have $(M_q,W(q))$ equal to
$(0,0),(2,1),(5,-2),(2,1),(0,0),(3,-1)$ in increasing label order.
The tests use given examples. No search over candidate configurations
is involved.

Run from the repository's research directory, with Lean 4.36.0 and
Python 3.10 or later on `PATH`.

~~~
python -B triples/verify_defect.py
~~~
