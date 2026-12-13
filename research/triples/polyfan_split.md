# Paying for reducible triangle components

Assume a violation for $120\le n\le179$. Let $S$ be the original
set, $t_r$ the number of lines with exactly $r$ originals and
$$
 e=t_2+\sum_{r\ge4}\binom r2t_r,\qquad
 e\le f=n-4-2[3\mid n]\le175 .
$$
The inequality follows by subtracting three pairs per exact triple
from $\binom n2$. In particular any high line has size at most 19.

We use the dual arrangement with the convention of the
[triangle construction](polyfan_cubic.md). A support is dual to an
original point, its pivot. Every support has at least 47 vertices.
In fact if a support has $N$ vertices of respective multiplicities
$k_i+1$, then
$$
 n-1=\sum_i k_i\le 2N+e/5 .
$$
For $k_i\ge3$ this uses
$5(k_i-2)\le\binom{k_i+1}2$, equivalent to
$(k_i-4)(k_i-5)\ge0$. These high vertices contribute disjoint
sets of defects.

## Pieces and chains

Consider edge-connected pieces of triangular faces with all
vertices G. The pieces in the count have distinct vertices both
within and across pieces. In particular this holds after splitting
the link at its gaps and removing the original one-face ears.
Indeed a surviving copy was incident to at least two consecutive
triangles before removal, requiring at least three consecutive G
neighbors. Two such runs separated on both sides would require at
least eight neighbors. Retain just the vertices and edges of the
remaining faces.

For a piece with $v$ vertices and $b$ edges, put $j=3v-b$. At
each vertex take three places, one on each support, and join the
places on the support of each retained edge. This gives chains
including singletons provided that a whole support never occurs.
A cycle on a support would require every vertex and edge of its
circle, since edges join consecutive vertices and there is only
one copy of each vertex. The exclusion for reducible pieces is
given below. For an integral cubic with an off-curve original, its
direction from any pivot on the curve already excludes this cycle.
The vertex of that direction cannot be an exact triple entirely
on the curve.

Consequently $j$ counts the chains. Equivalently $2j$ counts the
missing incident rays, two per chain. At a vertex of retained
degree $k$ the $6-k$ missing rays contribute at most four, since
every retained vertex lies in a triangle. Each of those rays has
an actual regular neighbor supplied by the G star.

## A chosen line factor

Suppose the cubic of the piece is reducible over the complex
numbers. Choose **any** line factor $L$ of it once for the piece.
By propagation across edges, every face gives the same cubic.
By the [classification of its factors](polyfan_cubic.md#which-original-points-can-be-on-one-line-component)
each line factor is real and contains exactly one entire row of
four of the twelve originals in each face table. For a conic and a
line the line must cover a row. For three lines all three rows
must be the three disjoint sets of four displayed points on the
factors. The row name for $L$ may change between tables.

In particular every retained vertex and **each of its six actual
neighbors**, retained or otherwise, has exactly one pivot on $L$
and two off $L$. Indeed choose one retained face through the
vertex. Its table contains that entire star, and every triple
takes exactly one entry in each row. The eight points of the other
two rows are off $L$. Put $r=|L\cap S|$, so $4\le r\le19$.

* A support with pivot on $L$ cannot occur in full, since it
  contains the high vertex dual to $L$.
* A support with pivot off $L$ has at most $r$ retained vertices.
  They need different partners on $L$, since a pair of originals
  determines one direction. This is less than the size of the
  support. Moreover a chain here with $s$ vertices has two
  additional neighboring vertices, one just beyond either end.
  These $s+2$ vertices are all distinct because the support has
  at least 47 vertices and $s\le19$. Each has a partner on $L$,
  so $s+2\le r$.

Write $i,o$ for the numbers of chains with pivot on and off $L$,
respectively. Each vertex gives two pairs of places, one on $L$
and one off. A pair of chains can meet at most once by its two
pivots. Also the chains off $L$ have $2v$ places in total. Thus
$$
 j=i+o,\qquad 2v\le io,\qquad 2v\le (r-2)o .
$$
One face already uses two distinct entries in each row, giving
$i\ge2$ and $j\ge6$. When $v>3$, two adjacent retained faces
exist. Label them $vwu,vwz$ as in the triangle table, using $v$
temporarily as a vertex name. Together they use seven distinct
supports $p_{-1},p_0,p_1,q_0,q_1,r_{-1},r_0$. This gives
$$
 j\ \ge\ j_*(r,v)=
 \max\left\{6+[v>3],\
      \left\lceil\sqrt{8v}\right\rceil,\
      2+\left\lceil\frac{2v}{r-2}\right\rceil\right\}.
$$

All pieces assigned to **the same line** $L$, even on different
cubics, use distinct retained vertices. Each such vertex uses
two different pairs in $(S\cap L)\times(S\setminus L)$, and a pair
cannot recur at another vertex. Thus their combined size satisfies
$$
 \sum_{\text{assigned to }L} v\le
 \left\lfloor\frac{r(n-r)}2\right\rfloor
 \le V_r=\left\lfloor\frac{r(179-r)}2\right\rfloor .
$$

## The high-line allowance

Use $p\in[11,24]$ and the [local prices](fan_local.py) $X,E,A$
for an ordinary vertex, a failed sector and a high neighbor.
The fourfold prices interpolate linearly between these rows.

| $p$ | $4X$ | $4E$ | $4A$ |
|---:|---:|---:|---:|
|11|−47|92|122|
|12|−54|96|132|
|18|−108|138|192|
|24|−150|180|252|

Euler's formula in the projective plane gives the sum of
face lengths minus three per face as
$t_2-3-\sum_{r\ge4}(r-3)t_r$. A face of length $d\ge4$ has
$d\le4(d-3)$ failed sectors. At most $2\sum_{r\ge4}r t_r$
rays go from ordinary or regular centers to high vertices.
Using $6t_3=n(n-1)-2e$, the local lower bound after these
allowances therefore retains the following positive term for
every high line.
$$
\begin{aligned}
 6t_3-Xt_2-4E\left(t_2-3-\sum_{r\ge4}(r-3)t_r\right)
                 -2A\sum_{r\ge4}r t_r
 &\ge n(n-1)-(2+X+4E)f+12E+\sum_{r\ge4}\Delta_r t_r,\\
 \Delta_r&=(X+4E)\binom r2+4E(r-3)-2rA .
\end{aligned}
$$
Here $2+X+4E$ is positive throughout the interval.

A connected piece has Euler characteristic $\chi\le1$. Indeed
there is a boundary edge, since otherwise propagation across all
faces in the arrangement would cover a whole support. Over
$\mathbb F_2$, the face boundaries are independent. A sum vanishing
on edges would have zero coefficient at a boundary face and equal
coefficients across shared edges. Thus the number of faces is at
most $b-v+1$, the dimension of the graph cycle space.

The score to be covered for a reducible piece satisfies
$$
 6v-pj+(6p-18)\chi
 \ \le\ \max\{0,6v-pj_*(r,v)+6p-18\}
 \ \le\ \Delta_r\, v/V_r .
$$
The [integer check](polyfan_split.py) verifies the final inequality
at the four prices for every $4\le r\le19$ and $3\le v\le V_r$.
The minimum of $\Delta_r$ minus $V_r/v$ times the middle expression
is 174, at $(p,r,v)=(11,5,6)$. The check uses 60,832 integer
comparisons. The inequalities against zero and against the affine
expression each interpolate on the three price intervals.

Summing first over pieces assigned to a given $L$ and then over
lines absorbs all reducible scores in $\sum_{r\ge4}\Delta_r t_r$.
This leaves the lower bound $n(n-1)-(2+X+4E)f+12E$ for the
integral pieces. The finite arithmetic check assumes the geometric
and local-price inputs above.
