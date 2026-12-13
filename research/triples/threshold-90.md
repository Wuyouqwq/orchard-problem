# A conditional threshold of 90 by completing a sector

The new interval is $90\le n\le119$. For $n\ge120$ use
[the previous implication](threshold-120.md). The proposed number
of lines containing exactly three of $n$ distinct real points is
$$F(n)=\lfloor n(n-3)/6\rfloor+1.$$
The [Lean entry](orchard_90.lean) rules out the numerical input for
every integer $n\ge90$. Applying it to the plane requires the
geometric reduction below and in the linked arguments, including
the external finite price and label verifications. The
[cyclic construction](cubic.md) supplies a separate lower witness.

The main gain comes from a cubic through eight points in a
three-by-three array of intersections. It forces two failure bits
at a regular vertex to agree. A second restriction pairs the ends
of the same one-face ear. These arguments apply before any test of
how many points lie on one cubic. In particular there is no assumed
large closed coset and no angular or Fourier cutoff in this extension.

## Reduction and size range

Assume $T>F(n)$ for the number $T$ of exact triples. Put
$$\delta=2[3\mid n],\quad f=n-4-\delta,\quad e=\binom n2-3T\le f.$$
Use [the same family](threshold-120.md#the-family-and-the-cut)
of integral cubics with at least twelve smooth originals. Bézout
gives pairwise intersections of size at most nine and finiteness.
Let $m$ be the largest size, zero for an empty family, and write
$k=n-m$. Count singular originals outside the smooth set.

For $k=0$ apply [the all-smooth bound](cubic.md). For $k>0$ with
$m\ge4k+14$ we have $5m\ge4n+14$ and hence $m\ge75$. Use the
[quarter argument](quarter.md). This leaves exactly
$$0\le m\le\lfloor(4n+13)/5\rfloor.$$
In particular each cubic in the family has an off-curve original.
The certificates include all integer sizes in this range, even
those from one through eleven that cannot occur as a maximum.

For a curve of size $a$ let $L$ be six times the number of exact
triples on its smooth originals. Take
$D(a)=a(a-1)$ for $a<17$ and $D(a)=a(a-3)+6$ otherwise.
Use $L\le D(a)$ on every row. For a removed curve of size $m$ use
$$
 L\le U(n,m)=\min\{D(m),\,n(n-1)+f-3mk-w(n,m)\}. \tag{1}
$$
The cut identity has $W=3(g+g')/2+O+f-e$ in place of $w$, with
$g,g'$ the ordered defects in the two parts and $O$ six times
the number of exterior triples. The [two-rectangle and restoration
proof](deep-cut.md) uses only its row tests and $m\ge11$,
$m-k\ge15$ on the positive rows. The [new table](close_cut.csv)
covers every $3k\le m<4k+14$ here, 241 rows with 234 positive
bounds. Elsewhere use $w=0$. The [kernel scan](orchard_close_scan.lean)
checks all the tests and uses `OrchardDeepCut.from_row` to prove
$w\le W$. The [integer replay](deep_cut_base.py) separately checks
19,604 translation losses and 21,471 hole counts.

## Local restrictions before deletion

Use the letters G, R, X and H of the [star count](fan-stars.md).
All supports have at least 28 vertices and all high lines have at
most 15 originals, by $2N\ge n-1-e/5$ and $\binom r2\le e\le115$.
These replace 47 and 19 wherever the
[chain count](polyfan_split.md#pieces-and-chains) needs the
two neighbours just beyond the ends of a chain. In particular
$28>15+2$.

* With neighbours $A,V,W,B,C,D$ at R, suppose $A,V,W$ are G
  and $V$ has five G neighbours. The two sectors next to $C$
  have [equal failure bits](polyfan_close.md#equality-of-the-two-opposite-failure-bits).
  For instance if the sector between $B,C$ is triangular,
  the stars at $A,V,W$ give eight originals on one cubic.
  A missing ninth support would put a fourth point of the
  cubic on a line with exactly three originals. The line-factor
  classification forbids that component. This also covers
  reducible cubics. The argument allows $C$ to be ordinary.
* An [ordinary quadrilateral and the extended cold test](polyfan_close.md)
  constrain the opposite sides of a failed sector. The price for
  an opposite claim can use the extra Euler allowance from high
  corners and faces with more than four sides.
* A [paired ear](polyfan_80.md#the-two-ends-of-an-ear) is inspected
  at the two flags of its unique triangle. Both flags see a live
  other end or neither does. If both inspected rays were ordinary
  with adjacent triangles, two different supports would share
  two points. The [two-failure test](polyfan_80.md#two-failures-across-a-triangle)
  charges both claims at a marked edge to a single opposite corner.

After the [simultaneous deletion](fan-stars.md#delete-the-one-face-ears)
the contributions use the same pieces at all prices. For
$P=4p$ between 44 and 96 take the
[refined prices](polyfan_80.md#prices-and-verification) with
linear interpolation. Write $X=\lceil16X_p\rceil$ and
$E=\lceil16E_p\rceil$. The high price is $A=48+10P$.
Rounding up is safe since the ordinary count and the total
failed-corner allowance are nonnegative. In sixteenths the
integral pieces satisfy
$$
 \sum\big(96v-4P(j-6)-288\big)
 \ \ge\ 16n(n-1)-(32+X+4E)f+12E. \tag{2}
$$
Indeed if $x$ counts ordinary vertices and $a,b$ sum
$\binom r2,r-3$ on the high vertices, charge $4E(x-3-b)$
for the entire corner allowance. The reducible pieces and
all high rays cost at most $(X+4E)a+4Eb$. Now use
$x+a=e$, $6T=n(n-1)-2e$ and $32+X+4E>0$.
The [Lean summation](orchard_close_bill.lean) takes both
aggregate inequalities as input.

## A closed-grid bound

Let $h$ count a complete coset of smooth originals closed under
the collinear completion law, and let $\ell=n-h$. We have
$\ell\ge n-m\ge16$ in this interval. With $z$ flexes the grid has
$(h^2-3h+2z)/6$ nominal triples. Each exact triple with exactly
two members must use one of at most $h-z$ tangents. Each remaining
triple uses an exterior pair. Thus
$$
 n(n-1)-2f\le 6T\le h^2+3h-4z+3\ell(\ell-1).
$$
In fact for every $\ell\ge9$ this gives
$$ h\le\left\lfloor\frac{n+3}{2}\right\rfloor . \tag{3}$$
Otherwise $h\ge\ell+4$ and
$$
 \ell(h-\ell)-3h+4=(\ell-3)(h-\ell-4)+\ell-8>0,
$$
contradicting the displayed count. The arithmetic is
[`OrchardClose.circle_bound`](orchard_close_scan.lean).

Use (3) for the full single circle and for the full pair when a
PPP triple occurs as well as PQQ. A full pair with PQQ alone still
has to pass $(N-k')(k'-1)\le f$, where its size is $2N$ and
$k'=n-2N$. No assumption of closure is made in this last test.
For all other steps use the [label argument](fan-labels.md) and
[the two independent partitions](threshold-120.md#two-independent-partitions)
unchanged. In particular an expanded class of size $v$ requires
at least $v+J+3$ triples, using its own number $J$ of labels.
The pair alternative omits expansion. The two partitions on an
ordinary curve have the same total number of retained vertices.
They can have different lists of parts.

## Interval proof and a limiting case

Use [one scalar for all prices](threshold-120.md#one-scalar-for-all-prices)
with the same matrix. The [23 blocks](close_rows.csv) use 31 closed
intervals. In each, $D$ denotes the positive demand left from (2)
after the optional primary removal. At upper size $N$ and lower
primary size $b$ the remaining incidence budget is
$$
 B(t)=
 \begin{cases}
 N-t^2/9&b=0,\\
 N-b-b(t-9)^2/(9(b-9))&b>0.
 \end{cases}
$$
For each positive [secondary cost](close_fees.csv) $c_a$
we have $t<a$ and
$$1000D(a-t)^2>1001c_a(a-9)B(t).$$
The scan checks the stronger ratio by exact integers. Lean checks
the required strict comparison without the additional factor.
Its generic lemma also checks an auxiliary derivative constraint
for a variable upper size. Each block here applies the lemma only
at its reference size $N$. The [search](fan_cover.py) imposes
the same auxiliary slope constraint together with the interval
tests. Adjacent closed intervals meet, and the last one reaches
the upper root of $B$.

For $n=91,m=75$ the loss bound $453$ gives $U=4224$.
At $P=44$ the revenue is $39942$ and the primary allowance is
$38800$. This leaves $D=1142$. The interval $[0,20.257]$
uses $b=75,N=91$ and has just four positive secondary costs.

| $a$ | 22 | 23 | 24 | 25 |
|---|---:|---:|---:|---:|
| $c_a$ in sixteenths | 96 | 224 | 432 | 544 |

Here the minimum of
$(D-c_a(a-9)B(t)/(a-t)^2)/16$ is $3271/808$.
Over all 30 sizes the smallest such slack is $799/604$ and the
smallest demand in the same units is $571/8$.

## What the checks cover

* [The local checks](polyfan_80.py) and
  [the independent orientation audit](polyfan_80_audit.py)
  use 65,370 and 658,310 comparisons. Each also checks 61,460
  reducible costs. They use the geometric restrictions above.
* [The generator](close_cover.py) checks all 2,604 pairs $(n,m)$,
  691 distinct positive quadratic comparisons and agreement with
  [the Lean data](orchard_close_data.lean). The [independent
  audit](audit_close.py) reads the raw local table, recomputes
  6,935 curve bills by inverted partitions and maximises the
  original rational quotient on each closed interval. With
  multiplicity there are 151,082 positive comparisons in the
  [per-size report](every-close-n.csv).
* The [kernel proof](orchard_close_scan.lean) checks coverage and
  the price, loss and interval comparisons. The [common matrix
  argument](orchard_fan_bill.lean) uses an actual family at every
  price. Its external inputs include legal partitions and finite
  potential bounds, as detailed for [120](threshold-120.md).
  The [entry](orchard_90.lean) proves
  `OrchardScale.exclude_from_90`, `conditional_upper_90` and
  `conditional_maximum_90`. The last two require the reduction
  from a violation. Equality also requires a realised lower bound.

From the directory containing `triples/`, run

```sh
python -B triples/verify_90.py
bash triples/verify_lean.sh
```

Use `--skip-flows` on the Python command to reuse the checked
integer label table shared with 120. To regenerate this extension
run `python -B triples/close_cover.py --write` followed by
`python -B triples/audit_close.py --write`. For the full range
and remaining review obligations see the [guide](README.md) and
[geometry audit](geometry-audit.md).
