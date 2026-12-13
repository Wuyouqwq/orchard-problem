# A second short path and distinct pivots at 222

The [entry theorem](orchard_222.lean) adds $222\le n\le224$ to
[the proof from 225](threshold-225.md). Write $\delta=2[3\mid n]$
and $Q=n-\delta$. The [opposite cut](opposite.md) makes a second
short path available when both rejecting ends send. In the other
case use an unclaimed singleton allowance. The mean cover bill
and the unchanged six-direction demand are
$$
 \overline{J_9}\le173Q/2-631-344t_4-71X,\qquad
 H_p=n^2-15n+74-(19n/2-71)p+(14+19p/2)\delta.
$$
The [geometric review](geometry-audit.md) lists assumptions still
needed to apply the numerical theorem to real points, including
the separate witness for equality.

## A dominant smooth cubic

For $m=n-k\ge161$ use [the two pivot prices](threshold-258.md#different-numbers-of-positions-at-the-two-types-of-pivot)
with $W=r(m)+120$ through 185, where
$r(a)=\lceil(414a-3675)/50\rceil$. The [rank proof](ranked.md)
applies since the zero-hole margin for a single orbit of order
120 through 185 is at least 285. Above 185 use the earlier rate.
Keep the entirely smooth and small-exterior cases as before.
With $U=k(m-k+1)$, use the budget
$\lceil(694Q-5056)/9\rceil$ for $k\le54$ and
$2(693Q-5052)-U$ in the other comparison.
For $k\ge4$ there are 48 uniform cases, 12 excluded by price
and 117 left, all with $m\ge164$ and $19\le k\le59$.

Use the [two rectangles](threshold-237.md#removing-just-the-diagonals-that-occur)
and $M=\min(125-k,\lfloor(m-9)/2\rfloor)$.
For $M<x<m-8$ put $y=m-x$. The 394 intermediate translations
surviving $xy\le D$ and $(x-2k-2)y\le g$ have $164\le m\le176$.
Here $D$ bounds the number of ordered failures including the diagonal
and $g$ counts the internal nontriples. Put
$$
 h=\begin{cases}100&m\le167,\\101&m\ge168,\end{cases}
 \qquad h_0=\max(2m-2h+3,m-\lceil y/2\rceil).
$$
The [Lean comparison](orchard_peak.lean) gives
$x\ge h$, $D<(h-1)(m-h+1)$ and $130\le h_0\le185$.
We give the changes to the [folded-pencil proof](folded.md).
Each loss is at most $m-h$ or at least $h$. A class using more
than $h_0$ positions has step loss less than $2h-m$, so the
loss type is constant on each coset of the step subgroup.
The population $s$ outside the participating orbits satisfies
$s\le2h-4-m\le34$ and $2s<y$. The given high translation must
join two participating orbits.

* For $P,Q,Q$ with populations $p,q$ we have
  $h\min(p,q)\le D$, hence $\min(p,q)\le m-h$. If $q\le m-h$
  use the repeated-run bound on $2q+1\le h_0$ positions or the
  complete bound on at most $2q$ as at 225. Otherwise $p<q$.
  Matched rows, unmatched rows of $Q$ and outsider rows give
  $D\ge100p+(q-p)^2+s(q-s)\ge99(m-99)$, a contradiction.
  Indeed four times the middle expression is
  $200m+2s(m-100-3s)+2s(q-p)+(2(q-p)-50)^2-2500$.
  Use $s\le34$, $s\le200-m$ and $164\le m\le178$.
* For three distinct orbits of sizes $a\ge b\ge c$ put
  $v=b+c$ and $T=u/6\le(b-2)(c-2)$, for $u$ recognised
  directions on $j$ paths. When $T\le1764$ use $2u\le j^2+3$
  through 145 paths and $u\le10584$ thereafter to obtain
  $u\le73j$. Otherwise $v\ge89$, $b\ge45$, $s\le c$ and
  $a\le b+c$. All differences high would imply
  $2D\ge h(m-s)>2(h-1)(m-h+1)$. Thus there is also a low
  difference. As at 225, at least one of the two larger orbits
  completes its self-pairs outside the three. Each of its rows
  costs at least $2(a+b)-225$ internal nontriples.
  Since $g\le446$, $v\le a+b\le B=117$.

For a low difference sum the surviving positions over its whole
coset to get $hN\le2(ab+cs)$, where $N$ is the subgroup order.
The folded pencil gives at most $N-b+2$ usable columns on a
path at the chosen pivot orbit. Bound this by
$$
 G=\max\left(1,2+\left\lfloor
 \frac{16mv-8hv-16v^2+(4B-h-2m)^2}{16h}\right\rfloor\right).
$$
Indeed the numerator minus $16(2(ab+cs)-hb)$ is
$32(B-a-b)(b-c)+(4B-h-2m-4(b-c))^2$. With $l$ paths at the
other two orbits, $T\le G(j-l)$ and $4T\le l(v-4)$.
Put $R_3=1128$ at $m=172$ and $R_3=\max(1095,16m-1616)$
otherwise. The [kernel check](orchard_fold.lean) verifies
$90G(v-4)\le R_3(v-4+4G)$ in the 435 cases with
$164\le m\le178$ and $89\le v\le117$. Thus $15u\le R_3 j$.
The [population audit](audit_fold.py) uses 31,661 pairs, 612,078
triples, 23,830 folded bounds and 304 grids.

Use the [two costs at 225](threshold-225.md#large-smooth-sets)
with $R=\max(R_3,r(h_0))$ and $c=4(173Q-1262)-8mk$.
The least slack in the independent calculation over path counts
is $1207/30$ at $(n,k,x,b)=(223,51,111,273)$. For the retained
coset the [reinsertion argument](threshold-237.md#reinsertion)
still gives at most six outliers. The [independent audit](audit_augment.py)
visits 21,644 losses and 129,719 outlier and hole counts.
Of these 70,325 survive the energy test. The least direct margin
is 1,625 and the least endpoint margin is 457 at $(223,59,6,83)$.

## The remaining smooth sizes

Use the [shared budget](threshold-225.md#one-distinguished-class)
with $J_2=173Q-1262$ to exclude $141\le A\le160$ directly.
The least deficit is $95741/1641$ at $(223,141)$.
For $120\le A\le140$ with $x\le42$ exterior points on a
second curve use the [joint payment](joint.md). Count the actual
pivots of each mixed triple and charge the interior recognitions
on other curves to the same eight available positions. The
[Lean proof](orchard_joint.lean) also keeps the restriction from
a large complete pair when estimating the other classes.
The [comparison](check_mesh_range.py) has least margin $26/153$
at $(n,A,J_*)=(222,134,200)$, with allowance 5,460. The
[second check](audit_chain_range.py) uses all partitions of the
chain counts. Both [allocation](check_ranked.py) and
[reverse flow](audit_ranked.py) use 23,605 integer label models.

Use the [remaining interval comparisons](threshold-258.md#the-remaining-interval-comparisons)
with first removal size 77, $k\le147$, $\Phi\le54$ and $9n<77^2$.
The [conic comparison](components282.md#a-conic-cap-independent-of-the-older-prices)
at 87 and 112 gives at least 123 and 63.
Reference 223 transfers $30(223-4)-72=6498$. The
[29 new boxes](bands_scale.csv) have 58 rows.
The [per-size report](every-scale-n.csv) checks 32,487 cases,
34,266 reserves and 4,782 positive quadratics. Its least
positive demand on the three new sizes is $87/5$.
