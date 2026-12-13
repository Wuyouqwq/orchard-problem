# A conditional threshold of 80

For $n$ distinct real points let $T$ count lines containing exactly
three. The proposed maximum is
$$ F(n)=\lfloor n(n-3)/6\rfloor+1.$$
The [Lean entry](orchard_80.lean) excludes a numerical input at every
integer $n\ge80$. From 90 on it uses the [previous implication](threshold-90.md).
The upper bound in the plane requires a reduction from configurations
to these inputs. The lower bound requires the
[real cyclic construction](cubic.md). The geometry and part of the
finite verification remain outside Lean.

## Two ranges for the maximum cubic size

Suppose $T>F(n)$, $80\le n\le89$. Set
$$
 f=n-4-2[3\mid n],\qquad e=\binom n2-3T\le f.
$$
Use the [same finite family](threshold-120.md#the-family-and-the-cut)
of integral cubics with at least twelve smooth originals. Write $m$
for the largest size, zero for the empty family, and $k=n-m$.
Singular originals count in $k$.

For $k=0$ use [the smooth bound](cubic.md). For $k>0$ use the
[quarter argument](quarter.md) if **both** $m\ge70$ and $m\ge4k+14$.
Thus we need every integer size through
$\max(69,\lfloor(4n+13)/5\rfloor)$. The minimum size 70 in the
quarter argument matters here, in particular at $n=80$.

| $n$ | Incidence calculation | Angular calculation |
|---|---|---|
| 80 | 0–62 | 63–69 |
| 81 | 0–66 | 67–69 |
| 82 | 0–65 | 66–69 |
| 83 | 0–67 | 68–69 |
| 84 | 0–69 | none |
| 85 | 0–69 | 70 |
| 86 | 0–71 | none |
| 87 | 0–72 | none |
| 88 | 0–73 | none |
| 89 | 0–73 | none |

The [angular calculation](fibres-80.md) handles 17 pairs. A gap in
translation losses produces a closed subgroup coset containing all
but at most one of the $m$ points. Projection from points off the
cubic and a count of cross defects give a character with a large sum.
The two ends of the arc containing the low-failure rows must have
a common partner. Its label can be an endpoint or strictly inside.
The [preliminary tests](orchard_fibre_bound.lean) and the
[endpoint and interior scan](orchard_fibre.lean) verify the integer
inequalities in this argument. Closure here is a conclusion about the
generated coset. There is no assumption of full occupancy.

## Local charges and a projective obstruction

For the other 697 pairs use the same arrangement, labels and
simultaneous removal of ears as in the [sector calculation](threshold-90.md).
The new [boundary calculation](polyfan_curve.md) uses $u=p-7$.
A live boundary vertex with an original run of length $r$ is charged
$p+u(r-4)$ with a deduction on each side incident to an inactive
end. The deductions for $r=3,4,5$ are respectively $1/2,(p-6)/2,u$.
Every such vertex still pays at least six. The sum of deductions per
ear is at most $2u$. For a piece with $v$ retained vertices, $j$
chains and Euler characteristic $\chi\le1$ the amount left is at most
$$ 6v-pj+(9p-42)\chi\le 6v-pj+9p-42 .$$
Pieces lacking an interior star can be omitted. An interior star has
six distinct retained neighbours and nine supports. At $v=7$ the
hexagon and its six radii have $j=9$ and the amount is zero. Use
one common stock of pieces with interior stars and $v\ge8$ at
all four prices.

A [restriction on neighbouring regular vertices](polyfan_curve.md#two-regular-vertices-with-an-ordinary-neighbor)
prevents a fully triangular GRRRXR word from repeating across its
middle R. Two chains on different supports would otherwise share
both endpoints. At $p=12$ there is a further
[projective obstruction](polyfan_peak.md). A quadrilateral with
one ordinary corner and three adjacent triangles cannot have all
the listed exterior sectors. In the square frame, opposite rays
give $uv<1$ and a second equation
$$ ab+bu/(1+u)+av/(1+v)=1. $$
Here $u,v$ are local distances, independent of the curvature
notation. The next two sectors force $u\ge a(1+b)$ and
$v\ge b(1+a)$, making the left side strictly less than one.
The local count also pairs the two sectors beside an ordinary
corner and tracks the second failure at an ordinary neighbour.
It pays exceptional claims from the Euler allowance for longer
faces and high corners.

Put $P=4p$. Write $X_p,E_p$ for the ordinary and corner rates.
The high-ray price is $3p-1$. Use the following exact values.

| $P$ | $X_p$ | $E_p$ |
|---:|---:|---:|
| 48 | $-42/11$ | $373/22$ |
| 54 | $43/45$ | $1507/90$ |
| 64 | $-25/52$ | $1971/104$ |
| 72 | $-7/8$ | $247/12$ |

In sixteenths the integral pieces satisfy
$$
 \sum (96v-4P(j-9)-672)\ \ge\
 H(n,P)=\left\lfloor16\big(n(n-1)-(2+X_p+4E_p)f+12E_p\big)\right\rfloor .
$$
To see this, let $x$ count ordinary vertices and $a,b$ sum
$\binom r2,r-3$ at high vertices, so $e=x+a$. The full allowance
for failed corners is $4(x-3-b)$. The reducible pieces together
with all high rays cost at most $(X_p+4E_p)a+4E_pb$ in original
units. Substitute these bounds and $6T=n(n-1)-2e$ in the local
inequality. The [Lean summation](orchard_curve_bill.lean) works
with a common denominator and rounds down once, at the end.

## Two partitions and one incidence matrix

For a curve of size $a$ let $L$ be six times its exact triples
using only its smooth originals. As in the
[previous reduction](threshold-90.md#reduction-and-size-range),
take $D(a)=a(a-1)$ for $a<17$ and $a(a-3)+6$ otherwise. For every
curve $L\le D(a)$. For the primary curve of size $m$ use
$$ L\le U=\min(D(m),n(n-1)+f-3mk-w). $$
The [cut table](curve_cut.csv) covers $3k\le m$ through the incidence
cap, 60 rows with 57 positive $w$. Elsewhere $w=0$. The
[two-rectangle and restoration proof](deep-cut.md) applies on these
rows since $m\ge11$ and $m-k\ge15$. The [kernel scan](orchard_curve_scan.lean)
uses `OrchardDeepCut.from_row` to prove the lower bound on the loss.

Use the [label capacities](fan-labels.md) on each piece and on
each class of pieces. Restrict the full closed grids by the
[complete grid bound](threshold-90.md#a-closed-grid-bound) with
$n-m\ge9$. Use the same two-circle alternative as at 90, including
the necessary test $(N-k')(k'-1)\le f$ for $2N$ grid members and
$k'=n-2N$ outsiders. Its PQQ part needs no expansion. Allow its PPP
part only for $2N\le\lfloor(n+3)/2\rfloor$.

For each nonempty ordinary class with $v$ vertices and $J$ labels
there are at least $v+J+3$ exact triples. Each class contains at
least one retained piece. Thus both partitions have parts of size
at least eight, and the label count in each class is at least nine
by $J^2\ge12v-3$. A piece has at least nine chains by its interior
star. The [partition calculation](curve_bills.py) minimises $J$
on the classes and $4P(j-9)+672$ on the pieces separately, with
the same vertex total and only one extra three in the expansion.
The [Lean bound](orchard_curve_pack.lean) uses finite potentials
as in [the original partition argument](threshold-120.md#two-independent-partitions).

Finally use [one incidence matrix](threshold-120.md#one-scalar-for-all-prices)
at all prices. With block upper size $N$ and lower primary size $b$,
the budget for the remaining curves at scalar $t$ is
$$
 B(t)=
 \begin{cases}
 N-t^2/9&b=0,\\
 N-b-b(t-9)^2/(9(b-9))&b>0 .
 \end{cases}
$$
If $D_*$ is the remaining demand and $C_a$ the
[secondary cost](curve_fees.csv) for a permitted size, check
$1000D_*(a-t)^2>1001 C_a(a-9)B(t)$ and $a>t$ whenever $C_a>0$.
Lean checks the required strict inequality without the extra
factor. The last closed interval reaches the upper root of $B$.

For example, at $n=80,m=62$ the cut gives $w=84$ and $U=2964$.
At $P=48$ the revenue is 24119 and the primary allowance is 22368.
The remaining demand is 1751 through $t=20.768$.
The only positive secondary costs at sizes through 27 are

| $a$ | 22 | 23 | 24 | 25 | 26 | 27 |
|---|---:|---:|---:|---:|---:|---:|
| $C_a$ in sixteenths | 96 | 192 | 384 | 480 | 672 | 864 |

## Verification

Run the following from the directory containing `triples/`.

```sh
python -B triples/verify_80.py
bash triples/verify_lean.sh
```

Add `--skip-flows` to the first command to reuse the integer label
allocations checked at 120. To regenerate the new interval and cost
files use `python -B triples/curve_cover.py --write` followed by
`python -B triples/audit_curve.py --write`.

* The [boundary](polyfan_curve.py) and [independent](polyfan_curve_audit.py)
  checks use 156,888 and 1,579,944 local comparisons respectively,
  each with 79,440 reducible comparisons. At price 12 the two
  [additional](polyfan_peak.py) [checks](polyfan_peak_audit.py)
  use 6,845 and 66,405 local comparisons, each with 3,310 reducible
  comparisons. The [coordinate test](polyfan_peak_coordinates.py)
  expands the polynomial identities.
* The [interval generator](curve_cover.py) and
  [independent audit](audit_curve.py) check the [36 blocks](curve_rows.csv)
  with 64 closed intervals and 982 distinct positive comparisons.
  The [per-size report](every-curve-n.csv) counts 39,966 occurrences.
  The least demand is $1079/16$ and the least quotient slack is
  $5288279/14397264$ in original units. The [local runner](verify_80.py)
  compares both partition algorithms at all 5,576 inputs.
* The [angular audit](audit_fibre.py) covers the 17 additional cases.
  The [entry module](orchard_80.lean) proves `OrchardScale.exclude_from_80`,
  `conditional_upper_80` and `conditional_maximum_80`. Applying
  them still requires the [geometric reduction](geometry-audit.md),
  including the interpretation of the finite tests and actual lower witness.
