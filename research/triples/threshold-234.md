# A two-edge credit and the conditional threshold 234

For $234\le n\le236$ let $\delta=2[3\mid n]$ and $Q=n-\delta$.
The [new entry](orchard_234.lean) rules out the same types of
numerical alternatives as at [237](threshold-237.md). In particular
the large-cubic branch is part of the entry. The
[real-plane reduction](geometry-audit.md) and construction of the
lower witness remain separate.

## Local change

Use the [two-edge credit](short-payments.md). At a rejected proposal
toward an isolated G, the D vertex beyond the rejection is at
distance at most two from the cut. This also gives a saving when
that letter has no three-D reservation. In the cover it reduces
the price of a single G and removes the need for paired mixed
fees. The [rational comparison](check_short_rates.py) and
[independent slot calculation](audit_stars.py) check the two costs.
For $18\le p\le27$ the resulting bounds are
$$
 \overline{J_9}\le179Q/2-652-360t_4-75X,\qquad
 H_p=n^2-18n+86-(19n/2-71)p+(17+19p/2)\delta .
$$
In particular $H_{18}=n^2-189n+1364+188\delta$.

## Large smooth sets

Keep the [two diagonal allowances](threshold-237.md#removing-just-the-diagonals-that-occur)
and the same notation. For $m=n-k\ge161$ the effective price for
$k\le54$ is $\lceil(718Q-5224)/9\rceil$, and for $k\ge55$ the
available amount is $2(717Q-5220)-k(m-k+1)$. With $k\ge4$ the
uniform test applies to 84 sizes, 42 fail the price, and 87 remain.
They satisfy $174\le m$, $31\le k\le61$.

Use $M=\min(132-k,\lfloor(m-9)/2\rfloor)$. For $M<x<m-8$ and
$y=m-x$ the [independent check](audit_augment.py) finds 257
overlaps after the two rectangle tests. The
[kernel verification](orchard_diagonal.lean) permits the same
general bounds as at 237 with $m\ge174$ in place of 175. In the
tighter estimate allow $m\ge176$ in place of 177. There are 196
tighter and 61 general overlaps.

Here are the endpoint details for these extensions of the
[class bounds](threshold-237.md#the-two-class-bounds).

* When $m<177$ a single run has length at most 165 in general
  and 159 in the tighter estimate. With $a=82,79$ respectively,
  $D<(a+1)(m-a-1)$ forces the loss of every power of the step
  to be at most $a$ if a longer run exists. Indeed the first loss
  is at most $m-165$ or $m-159$ and adding it to $a$ stays below
  $m-a$. The exceptional translation is outside the subgroup,
  giving $y\le2(m-166)$ or $y\le2(m-160)$, both impossible.
  The resulting bounds $\lceil3\cdot157^2/4\rceil$ and
  $\lceil3\cdot151^2/4\rceil$ fit $C$ and $C_1$ respectively.
* For a complete single orbit in the tighter estimate at $m=176$,
  size $N\ge145$ would leave $27\le s\le31$ outsiders and
  $s(N-s-k-1)>g_0$. Two complete orbits still have size at most
  78 each. The two separate incomplete runs still use at most 118
  entries. For a repeated orbit with one orbit full use $s\ge15$
  or $s\ge20$ outside the same exceptional subcases as at 237.
  With $Q'$ full, use $3(p-2)(q-7)+3$ and $p+q=m-s$ or
  $2p\le y$. With $P$ full use $3(q-5)(q-6)$ and the corresponding
  bound on $q$. The [independent comparison](audit_diagonal.py)
  checks every eligible population including the involution case.

Keep $B,\Gamma,\rho$ and the [two-price argument](threshold-237.md#combining-the-charges)
with $c=4(179Q-1304)-8mk$. The extended windows and all three
strict comparisons hold. The independent integer partition
calculation has least slack $5981/6$ at $(n,k,x,b)=(235,57,117,261)$.
After this exclusion there are at most six outliers. Use
[the same energy bound](threshold-237.md#reinsertion) with the
new $M$. The independent pass visits 16,529 translation losses,
97,163 outlier and hole counts and 59,745 survivors of the energy
comparison. The least reinsertion margin is 3,425 and the least
endpoint margin is 747.

## Through size 160

Use the [two-system proof](threshold-243.md#compare-the-two-systems)
with $J_2=179Q-1304$. All sizes $147\le A\le160$ fail the price,
with minimum deficit $11513/209$. For $143\le A\le146$ and
$x\le42$ the [direct test](check_mesh_range.py) has least margin
$1846/5229$. The remaining incidence comparisons again use first
removed size 86. Now $k\le150$, $9n<86^2$ and $\Phi\le54$.
At $87,112$ the first [conic comparison](components282.md#a-conic-cap-independent-of-the-older-prices)
gives at least 123 and 1,048.

The reference 235 transfers $27(235-4)-72=6165$.
The [13 new boxes](bands_scale.csv) use 26 rows. The
[per-size report](every-scale-n.csv) checks 29,058 size cases,
38,973 reserve comparisons and 1,914 positive quadratics.
The least positive demand in these three sizes is $13619/40$.
