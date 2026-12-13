# Exposed blocks and the conditional threshold 231

Take $231\le n\le233$, $\delta=2[3\mid n]$ and $Q=n-\delta$.
The [entry theorem](orchard_231.lean) excludes both numerical
alternatives, extending the [234 result](threshold-234.md).
The [reduction from the real plane](geometry-audit.md) and the
realisation of the lower witness are still hypotheses.

## The two prices

Use the [exposed-block proof](exposed.md). At an ordinary payer
each triangular sector supplies at most one transferred edge.
On a special quadrilateral a shared missing apex with two adjacent
two-letter blocks has only one triangular sector between D rays.
It can pay a single transfer, complementary to the payment at a
split vertex. The [endpoint calculation](check_exposed.py) and
[second calculation](audit_exposed.py) use these incidences. They
test the costs for the indicated local alternatives.
For $18\le p\le27$ use
$$
 \overline{J_9}\le177Q/2-648-354t_4-73X,\qquad
 H_p=n^2-15n+74-(19n/2-71)p+(14+19p/2)\delta.
$$
In particular $H_{18}=n^2-186n+1352+185\delta$.

## The large-cubic branch

Keep the [two rectangle bounds](threshold-237.md#removing-just-the-diagonals-that-occur).
Write $m=n-k\ge161$ for the smooth population and $D,g_0$ for
the caps on completion failures and internal nontriple directions.
The two effective budgets for $k\le54$ and $k\ge55$ respectively
are $\lceil(710Q-5192)/9\rceil$ and $2(709Q-5188)-k(m-k+1)$.
With $k\ge4$, 75 sizes are uniform, 36 fail the price and 93
remain, with $m\ge172$ and $28\le k\le60$.

Use $M=\min(130-k,\lfloor(m-9)/2\rfloor)$. With $M<x<m-8$
and $y=m-x$, the [independent computation](audit_augment.py)
finds 243 intermediate overlaps after the first two tests.
The [kernel scan](orchard_diagonal.lean) verifies that all of
them satisfy
$$
 172\le m\le182,\quad 50\le y\le74,\quad m-2y\ge34,\quad
 4D+1100<m^2,\quad D<78(m-78).
$$
Thus all use the tighter [class bound](threshold-237.md#the-two-class-bounds).
Here are the details for the new range.

* Two full orbits have $2N\le\max(2y,m-\lceil y/2\rceil)\le157$,
  so $N\le78$. A complete single orbit of size $N\ge145$ would leave
  $25\le s=m-N\le37$ outsiders. Then
  $s(N-s-k-1)\ge25(145-37-60-1)>g_0$ since $g_0\le2(Q-4)$.
* For a single incomplete run take the length limit $l=155$
  at $172,173$, $157$ at $174,175$, $159$ at $176$, and $160$
  above. In a longer run the first loss is at most $m-l$.
  Since $77+(m-l)<m-77$, every power has loss at most 77.
  The exceptional translation would have $y\le2(m-l-1)<50$.
  In each case $\lceil3(l-8)^2/4\rceil\le C_1$
  with $C_1=\lfloor3(m-7)^2/5\rfloor+3$.
* With one full orbit and two separate runs the number of usable
  entries on the latter is at most $2(m-7)/3\le118$, so the
  increasing chains still give $95j$ for $j\ge164$.
  For $P,Q',Q'$ with populations $p,q$ and one orbit full,
  write $s=m-p-q$. If $y\le2s$ then $s\ge25$. In the noninvolution
  case with $p\le y$ use $12s^2>1100+3\cdot34^2>12\cdot19^2$.
  Thus for $q>p$ use $3(p-2)(q-7)+3$ with $p+q\le m-20$
  or $2p\le y$ in the involution case. For $q<p$ use
  $3(q-5)(q-6)$ with $q\le\max(74,\lfloor(m-21)/2\rfloor)$.
  Both fit $C_1$. The [population audit](audit_diagonal.py) checks
  the actual populations with their ordered failures.

In the [two-price estimate](threshold-237.md#combining-the-charges)
take $c=4(177Q-1296)-8mk$. The tight window and all three strict
comparisons pass. The general window was also checked down to 172,
with $\Gamma\ge13403$ there, though no new overlap requires it.
The independent partition check gives least slack $1739/2$ at
$(n,k,x,b)=(232,57,116,253)$. There are at most six outliers
after this exclusion. The same [reinsertion argument](threshold-237.md#reinsertion)
visits 17,576 losses and 103,839 outlier and hole counts.
The unrelaxed energy inequality leaves 62,053 pairs. The least
direct margin is 3,002 and the least endpoint margin is 961.

## Sizes through 160

Use the [two-system argument](threshold-243.md#compare-the-two-systems)
with $J_2=177Q-1296$. The sizes $145\le A\le160$ fail the price,
with least deficit $13517/309$. For $143\le A\le144$ and $x\le42$
the [direct check](check_mesh_range.py) gives margin at least
$8287/25578$. The [remaining comparisons](threshold-258.md#the-remaining-interval-comparisons)
use first removed size 86, $k\le147$, $9n<86^2$ and $\Phi\le54$.
The first [conic comparison](components282.md#a-conic-cap-independent-of-the-older-prices)
at 87 and 112 gives at least 123 and 973 respectively.

The reference 232 transfers $30(232-4)-72=6768$. The
[11 new boxes](bands_scale.csv) have 21 rows. The
[per-size audit](every-scale-n.csv) checks 29,058 cases, 39,672
reserve comparisons and 1,512 positive quadratic comparisons in
these three sizes. The least positive demand is $10241/20$.
