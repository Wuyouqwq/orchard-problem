# Completing a sector from three consecutive G neighbors

Work in the dual real projective arrangement under a violation of
the orchard bound with $80\le n\le119$. Use the notation and pieces
of [the local star calculation](fan-stars.md). Write $t_r$ for the
number of vertices of multiplicity $r$ and put
$$
 f=n-4-2[3\mid n],\qquad
 e=t_2+\sum_{r\ge4}\binom r2t_r\le f\le115 .
$$
Every support has at least 28 vertices. In fact the
[pair count](polyfan_split.md) gives $2N\ge n-1-e/5\ge56$
for the vertex count $N$ on that support. Every vertex has
multiplicity at most 15.

A regular vertex has multiplicity three. It is **G** if all six
neighbors are regular and all six incident faces are triangles.
Other regular vertices are **R**. The letters **X** and **H**
denote ordinary and high vertices of multiplicity two and at
least four respectively. A sector fails when its face has at
least four sides. Orders around a vertex may be reflected together
with the labels.

Three additions to the original local calculation suffice.
The first is an exclusion in a single R star. The second uses a
quadrilateral with opposite ordinary corners. The third records
one more bit at certain edges and uses the extended cold test.
The original charges, flag deductions and definition of a piece
are unchanged.

## Equality of the two opposite failure bits

Let $O$ have type R with neighbors in the order
$$
 A,V,W,B,C,D .
$$
Suppose $A,V,W$ are G and $V$ has five G neighbors. Then
**the two sectors at $O$ incident to the ray toward $C$ have the
same failure bit**. This is precisely the case marked m11 at
the ray toward $V$. If its ray has index $i$ and $f_j$ marks the
sector from ray $j$ to ray $j+1$, this means
$f_{i+2}=f_{i+3}$, with indices modulo six.

Indeed the four sectors from $D$ through $A,V,W$ to $B$ are
triangular. The neighbors $D,B$ are regular since they touch
$A,W$ respectively. Suppose $BOC$ is triangular. We show that
$COD$ is triangular too. Reversing the cyclic order will then
give the converse.

### Eight originals on a common cubic

At $V$ the only non-G neighbor is $O$. The other five neighbors
form a single run from $A$ to $W$ on the side away from $O$.
The four consecutive triangles of this run are GGG triangles
with successive ones sharing an edge. By
[the cubic of three G vertices](polyfan_cubic.md) they have the
same cubic $\mathcal C$, which therefore contains every original
support point in the three stars of $A,V,W$. This uses the
triangles before any removal of ears.

In the primal plane denote the original point dual to a support
by a lower-case letter. Name the three radial supports at $O$
and the five known exterior edges as follows.

| Support through | $AO B$ | $VO C$ | $WO D$ | $DA$ | $AV$ | $VW$ | $WB$ | $BC$ |
|---|---|---|---|---|---|---|---|---|
| Original point | $z$ | $x$ | $y$ | $a$ | $b$ | $c$ | $d$ | $e_0$ |

All eight originals lie on $\mathcal C$. In particular $B$ is a
neighbor in the star of $W$, so all three supports at $B$ occur
in that star. They include $BC$ because $BOC$ is triangular.
Likewise all three supports at $D$ occur in the star of $A$.
No assumptions about the multiplicity of $C$ are made.

The eight originals are distinct. An exterior edge misses $O$ by
its triangle, so its support differs from the three radial ones.
Two consecutive exterior edges are different supports because
at their shared regular endpoint the rays to their other ends are
separated by the ray to $O$ and are not opposite. Two exterior
edges without a common endpoint each use two of the three radial
supports. At a radial support used by both they have distinct
endpoints. Equality of their exterior supports would then make
that support radial, which is impossible.

### The missing intersection

For a dual vertex $T$ let $\ell_T$ be its primal line.
If $C,D$ have no common support of the arrangement, the point
$H_0=\ell_C\cap\ell_D$ is not an original point. The six neighbors
are distinct, so their six lines are distinct. The intersections
of the three row lines with the three column lines are

| | $\ell_B$ | $\ell_V$ | $\ell_D$ |
|---|---|---|---|
| $\ell_A$ | $z$ | $b$ | $a$ |
| $\ell_W$ | $d$ | $c$ | $y$ |
| $\ell_C$ | $e_0$ | $x$ | $H_0$ |

These are nine distinct points, eight on $\mathcal C$. Thus
$H_0\in\mathcal C$ by the
[elementary cubic pencil](polyfan_cubic.md#an-elementary-cubic-pencil).
Explicitly, subtract from the cubic a multiple of the product of
the three column lines to make the result vanish identically on
the first row. Divide by that row line. The remaining quadratic
vanishes at three distinct points on the second row, so is divisible
by that row line. The remaining linear form vanishes at two points
of the third row and therefore at $H_0$.

Now $\ell_D$ already contains three distinct originals on
$\mathcal C$, by the regular neighbor $D$ in the star of $A$.
The extra point $H_0$ would force $\ell_D$ to be a line component.
This is impossible even for a reducible cubic. Apply the
[line-factor classification](polyfan_cubic.md#which-original-points-can-be-on-one-line-component)
to the run triangle at $V$ containing $A$. Every line factor
contains four of its twelve originals, while $\ell_D$ contains
exactly three originals in the entire arrangement.

Consequently $C,D$ do have a common support. To see that this is
enough, lift the sector's face to its closed convex cone of fixed
support signs. The two neighbors of $O$ give extreme rays of
this cone. Their common support is different from either radial
support and cuts out a face containing both rays. In a bounded
affine section this is the edge joining the two neighbors. Hence
the sector is triangular. This proves the equality of bits.

When both sectors are triangles, $C$ may be ordinary. In that case
$BC$ and $CD$ use the same support. In particular the equality of
bits does not assert that $O$ must be G. The check below retains
the ordinary and high cases allowed by this equality.

## A quadrilateral with two opposite ordinary corners

For a quadrilateral $w,X,F,X'$ suppose $X,X'$ are both ordinary.
At each suppose its other three sectors are triangular, all four
neighbors regular, and the middle triangle of those three has a
triangle across its edge opposite the ordinary vertex. This is
impossible.

Indeed the cyclic orders at $X,X'$ are $(w,A,B,F)$ and
$(w,C,D,F)$. At the regular $w$ the neighbors $A,X,X',C$ are
consecutive, so $A,w,C$ are on one support. Likewise $B,F,D$
are on another. At $A$ the neighbors $w,X,B,V$ are consecutive,
where $V$ is the exterior triangle apex on $AB$. Likewise
$F,X,A,V$ are consecutive at $B$. Thus $V=wA\cap FB$.
These supports are distinct since otherwise $wA=AB$ at $A$.
The exterior triangle on $CD$ now has the same apex
$V=wC\cap FD$. This gives a cycle $w,A,V,C,w$ of consecutive
edges on one support. Its vertices are distinct by the opposite
rays at $w,A$ and by adjacency. Such a cycle cannot occur on a
support with at least 28 vertices.

### The +opp price

At R claim one +opp for every failed sector whose two neighbors
are ordinary and whose two adjacent sectors are triangles.
On a quadrilateral the opposite corner $F$ can be X, H or R.

* At X offer one for each failed sector with both bounding rays
  going to X vertices. This covers the case of an ordinary $F$.
* At X with a failed sector between two R rays, check the
  hypotheses at X of the preceding quadrilateral test. If any
  hypothesis fails, offer once for each of those two rays having
  a triangle on the other side. A regular $F$ gives at least one
  such exceptional X by the test. Its side to the claimant has
  a triangle by hypothesis.
* For a high $F$ use the unused failed-corner allowance at $F$.

Each ordinary offer specifies either the opposite claimant or
the neighboring claimant on the marked side. For the second
case, the exterior face to check is across the middle edge of
the three triangular sectors, indexed two sectors past the
failure. Its mark 1 denotes a nontriangular exterior face.

Write $q$ for the number of failed corners at R and X and put
$b_H=\sum_{r\ge4}(r-3)t_r$. By Euler's formula the difference
$$
 4(t_2-3-b_H)-q
$$
receives $3(d-4)$ from each face of length $d\ge4$, plus one
per H corner. The price $B$ for +opp satisfies $0\le5B\le3E_p$.
For a longer face ignore all offers and pay for at most $d$
claims from the $3(d-4)$ allowance, since $d\le5(d-4)$ for
$d\ge5$. On a quadrilateral a high corner pays for at most one
opposite claim since $B\le E_p$. No other new key uses this
allowance.

## Extending the cold test

Use [the cold test](polyfan.md#the-cold-test), keeping its notation
and assumptions except for the absence of failures at $X$.
Thus $w$ has neighbors $(V,a,X,b,X',c)$ of types GRXRXR, with
its only failed sector between $b,X'$. Neither $a$ nor $c$ has
a failure or high neighbor. Require just one failure at $X'$
and allow extra failures at $X$. This is still impossible.

The triangles $Xwa,XaU,Xwb$ remain by the conditions at $a,w$.
Only $XUb$ could be missing. The calculation up to $T,T'$ in
the cold test works unchanged. For clarity, the square frame is
$V=(0,0),a=(1,0),w=(1,1),c=(0,1)$, and
$$
 X=(1+x,1),\quad X'=(1,1+y),\quad
 b=(1,1,1-x),\quad
 T=(1,t),\quad t=(x-z-1)/x<0 .
$$
Here $b$ is homogeneous, $y>x>0$, $U,U'$ are the horizontal
and vertical points at infinity, and the horizontal support $UT$
has height $t$. This support cannot cut the open edge $wb$ on
the diagonal. In the order parameter $(1,1,1-s)$ its intersection
is at $s=1-1/t$. Hence $1-1/t\ge x$, or $1+(x-1)t\ge0$.
The vertex $h$ past $X'$ on $cX'$ still lies on the vertical
support $U'T'$ with height $y-z$, by the triangles at $X'$.
But
$$
 y-z-t=(y-x)+1+(x-1)t>0 .
$$
The open vertical edge from $U'$ to $h$ would meet $UT$ too
soon, by the same projective order as in the cold test.

### Recording the far failure bit

Use the [original a and e keys](fan-stars.md#matching-at-rr-and-rx-edges).
An R0 sector in the e key of $WX$ means that $X$ is ordinary,
$W$ is R and the sector belongs to a triangle $XWY$ with $Y$
also R and a G apex across $WY$. Append $@b$ to R0, where $b$
is the failure bit at $X$ just beyond this triangle across $XY$.

At $W$ this same bit is appended to the a key for $WY$.
Indeed the bit is the X bit of the original a key at $Y$.
At the RR edge subtract the two a keys with each end carrying
the other's X bit after the @. In a regular star allow both
values of each such unknown bit, using the same choice for the
corresponding e and a entries. At an ordinary star read all bits
from the sectors. Thus the refinements still cancel. For the old
cold key ignore the refinement and apply all old rules.

### The +freeze and +freeze3 prices

Consider $w$ as in the extended cold test, allowing reversal and
requiring only its prescribed word and sole failed sector at first.
The edges to $X,X'$ each have an R0 side. If both are R0@0,
claim one +freeze and, when the mark at $V$ is 3, one +freeze3.
These two zero bits mean that $XaU,X'cU'$ are triangular.

* For +freeze, on an RR edge with G and X apices offer once
  for each orientation where the first end has a failure and
  G mark 0 or 3 and the other has X bit 0 and a failure. Also
  offer at each failure-free R with a high neighbor for every
  incident RR edge having G and X apices with G mark in
  $\{0,1,2,4\}$ and X bit 0.
* For +freeze3 offer as in the original cold count at an R end
  with G mark 1, X bit 0 and a failure or high neighbor.
* For either price offer once per eQ-R0@0 edge at an ordinary
  vertex with at least two failures.

To see sufficiency, $V$ is an isolated G letter in the word at
$w$, so its mark there is 0 or 3. In the original matching table
the other end of the RR edge toward $a$ or $c$ must then have
mark in $\{0,1,2,4\}$, and specifically mark 1 for a mark 3
at $w$. Its X bit is 0 by the added test. If neither side offers
for the price under consideration then $a,c$ have no failures or
high neighbors. The extended cold test forces $X'$ to have an
additional failure and so to offer along $wX'$. Every offer
identifies $w$ and hence can cover at most one claim for its key.

## The resulting prices

Use the [original live-vertex charges](fan-stars.md#cost-of-a-live-vertex)
with $u=(p-6)/2$. Their proof requires $p\ge6$ and applies
throughout the range $7\le p\le24$. The same deductions and
ordinary-star restrictions are retained. The nonnegative prices
of +opp, +freeze and +freeze3 multiply claims minus offers.
The allowance for +opp has already been included above. With
$y=2\sum_{r\ge4}r t_r$ the total net charge is at most
$$
 X_p t_2+4E_p(t_2-3-b_H)+A_p y,\qquad A_p=3+5p/2 .
$$
Use the following columns and linear interpolation between them.

| $p$ | $X_p$ | $E_p$ |
|---:|---:|---:|
| 7 | $-11/2$ | $18$ |
| 12 | $-3$ | $18$ |
| 12.25 | $-29/8$ | $73/4$ |
| 12.5 | $-33/8$ | $37/2$ |
| 12.75 | $-285/64$ | $75/4$ |
| 13.5 | $-165/32$ | $39/2$ |
| 14 | $-61/11$ | $20$ |
| 15 | $-87/14$ | $21$ |
| 16 | $-20/3$ | $22$ |
| 24 | $-10$ | $30$ |

For the [reducible-piece payment](polyfan_split.md)
take $4\le r\le15$ and $V_r=\lfloor r(119-r)/2\rfloor$.
The lower bound 28 on the number of vertices on any support
is more than $15+2$ as needed there. If $i,o$ count chains
on and off the chosen line, respectively, then
$$
 i\ge2,\quad j=i+o,\quad 2v\le io,\quad 2v\le(r-2)o .
$$
Taking $s=\min(i,r-2)$ gives the strengthened chain bound
$$
 j\ge j_0(v,r)=\max\left(6+[v>3],\
 \min_{2\le s\le r-2}\left(s+\left\lceil2v/s\right\rceil\right)\right).
$$
For every $3\le v\le V_r$ compare
$$
 V_r\max(0,6v-pj_0+6p-18)
 \le v\left((X_p+4E_p)\binom r2+4E_p(r-3)-2rA_p\right).
$$
The right-hand side minus the left-hand side, divided by $v$,
has minimum 77 at $(p,r,v)=(7,4,5)$ over the listed prices.
The inequalities against zero and against the affine expression
each interpolate. Since the retained sizes on each line sum to
at most $V_r$, this pays for all reducible pieces.

As in [the original summation](fan-stars.md#from-local-charges-to-an-integral-curve-demand),
$2+X_p+4E_p>0$ and $6t_3=n(n-1)-2e$. The integral pieces alone
therefore satisfy
$$
 \sum (6v-pj+6p-18)\ \ge\
 n(n-1)-(2+X_p+4E_p)f+12E_p .
$$

## Verification

The first row of [the price table](polyfan_close.csv) gives $4p$
and the second gives the denominator for each column. Run both
checks from the repository root.

```text
python -B triples/polyfan_close.py
python -B triples/polyfan_close_audit.py
```

The [first check](polyfan_close.py) builds on the original
[star generator](fan_local.py). It uses 63,510 integer local
comparisons. The [independent audit](polyfan_close_audit.py)
rebuilds all orientations directly, including the two labels of
each G apex and both choices of every far bit. It checks 651,600
local inequalities and the abstract nine-point incidence table.
Both checks independently verify 61,460 high-line comparisons.
The second minimizes the chain count by varying $o$ instead of
$s$. Taking $o=v,i=2$ satisfies the relaxed product inequalities,
so it suffices to consider $o\le v$ in that minimization.
The optional SciPy proposal is separate from verification. The
geometric arguments, in particular the construction of the grid
and the matching of claims to offers, remain mathematical inputs.
