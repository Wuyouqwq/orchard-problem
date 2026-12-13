# A conditional threshold of 120 using short triangular pieces

We address the whole interval $120\le n\le179$. At $n=180$ the
[earlier proof](threshold-180.md) takes over. The target for the
number $t_3$ of lines with exactly three of $n$ distinct real points is
$$F(n)=\lfloor n(n-3)/6\rfloor+1.$$
The [numerical implication](orchard_120.lean) is a theorem of Lean
4.36.0. The reduction below, including the real geometry and the
finite allocations and partition costs, is subject to mathematical
and computational review. The [real cyclic construction](cubic.md)
supplies the lower bound separately.

The main change is to construct a cubic from even **one face**
whose three vertices have complete regular stars. The construction
propagates across edges. Deleting the one-face ears controls
the boundary while retaining the full original star at each vertex
counted. The six neighbours then give a simultaneous lower bound
on the number of triples used by each integer label class, even
when its vertices come from several disconnected pieces.

## The family and the cut

Assume a violation. Write $\delta=2[3\mid n]$, $f=n-4-\delta$ and
$e=\binom n2-3t_3$. Then $e\le f$ counts all unordered pairs not on
exact triple lines. Put in one family every distinct integral
cubic with at least twelve smooth originals. Here integral means
irreducible over the complex numbers. Its size counts only smooth
originals. Two different members intersect in at most nine points
by Bézout, so ten originals determine at most one member and the
family is finite. Let $m$ be its largest size, zero for an empty
family, and put $k=n-m$.

* For $k=0$ use the [smooth bound](cubic.md).
* For $k>0$ and $m\ge4k+14$, necessarily $m\ge70$ here.
  Apply the [quarter argument](quarter.md).
* In the remaining case $0\le m\le\lfloor(4n+13)/5\rfloor$.
  Each curve has an original off it since it has at most one
  singular point. The calculation below uses this case only.

For a curve of size $a$ let $L$ be six times the number of exact
triple lines of the full arrangement entirely among those smooth
points. Removing all other points preserves those triples, giving
$$
 L\le D(a)=
 \begin{cases}
 a(a-1)&a<17,\\
 a(a-3)+6&a\ge17
 \end{cases}
$$
by the pair count and the smooth bound. When a largest curve is
removed from the incidence calculation, improve its bound to
$$
 U=\min\{D(m),\,n(n-1)+f-3mk-w(n,m)\}.\tag{1}
$$
Indeed with $g,g'$ the ordered defects inside and outside,
$B$ twice the number of triples with two inside and one outside,
and $O$ six times the number entirely outside, the
[cut identities](defect.md) give
$$
 W=3(g+g')/2+O+f-e,\quad B+g=k(m-k+1)-f+W,
 \quad L=m(m-1)-B-g .
$$
The [translation and restoration test](deep-cut.md) gives $W\ge w$
in 297 cases, with 289 positive bounds. Put $w=0$ everywhere
else. In particular at $n=121,m=99$ it gives $W\ge750$ and
$L\le7353$. A singular original is outside throughout.

## The pieces and their neighbours

Use the [local calculation](fan-stars.md), with price $p=P/4$ and
$44\le P\le96$. The letters $X_p,E_p,A_p$ denote the ordinary,
failed corner and high ray prices from that calculation. For a
piece with $v$ vertices and $j$ chains put
$$
 I_P(v,j)=96v-4P(j-6)-288 .
$$
The contributions are signed and measured in sixteenths. One
common set of integral pieces satisfies, at **every** price,
$$
 \sum I_P(v,j)\ge
 H_P(n)=16\big[n(n-1)-(2+X_p+4E_p)f+12E_p\big].\tag{2}
$$

Here are the geometric links needed in using (2).

1. Each triangular face with three G vertices determines
   [one real cubic on twelve supports](polyfan_cubic.md).
   The two stars at either end of a common edge determine the
   same cubic. This applies before any ears are removed.
   The [reducible calculation](polyfan_split.md) pays for the
   reducible pieces using the unused high-line charges.
2. For an integral cubic every point in the twelve-support
   table is smooth. Each is on a displayed line with two other
   distinct points of the cubic, which rules out a singularity
   by intersection multiplicity. The nine supports of every
   retained star lie on its piece's curve. In the displayed
   table write the supports in the smooth group law as
   $p_i,q_j,r_k$ with $i+j+k=0$. Holding one index fixed and
   comparing neighbouring triples equates the increments in
   the other two rows. In particular the six permutations of
   $(-1,0,1)$ around a recentered star and the centre $(0,0,0)$
   give one step $h$ up to sign. The same step works on the
   next star since the shared edge exhibits it. Every retained
   vertex belongs to a retained face, so has neighbours with
   the required stars.
3. The [occupied-gap argument](fan-labels.md) shows that these
   shifts really are to the immediate smooth neighbours on the
   real components. It groups vertices by step, segments and
   sum label. On a curve without the complete-pair alternative
   each class has integer coordinates with fixed sum. Let $J$
   count the three projections of a class, with their sizes
   added. In a piece each chain keeps one coordinate, so its
   own three projections use at most $j$ labels. For a whole
   class we charge its distinct labels only once.
4. Adding the six neighbours of **every** vertex in a nonempty
   class of $v$ vertices occupies at least $v+J+3$ exact
   triples on that curve. A repeated neighbouring triple
   recovers its class from an unshifted interior member,
   so the enlarged sets from different classes are disjoint.
   This gives $\sum(6v+6J+18)\le L$. The argument for (2)
   counts only the centres. Neither (2) nor this last inequality
   sums neighbour sets on different curves as disjoint.

## Two independent partitions

For the five [integer models](fan-labels.md#integer-labels-away-from-a-pair-of-circles)
the [label allocations](fan_labels_costs0.csv) give bounds
$6v\le h j+E_h$ at the indicated nonnegative integer prices $h$.
Here $j$ means a chain count for a piece or the label count $J$
for a class. Use the maximum allowance in each column over the
five models and also impose $12v\le j^2+3$. Every part has at
least three vertices. The latter inequality implies $j\ge6$.

For the single-circle column alone we can limit the model size to
the smaller of $a$ and the following cap.

| $n$ | 120–121 | 122–125 | 126–140 | 141–150 | 151–179 |
|---|---:|---:|---:|---:|---:|
| Circle cap | 67 | 69 | 76 | 81 | 96 |

A full circle containing a triple is a coset closed under completion.
For each excluded size $s$ through $\lfloor(4n+13)/5\rfloor$, with
$\ell=n-s$, the [zero-hole restoration test](augmented.md) gives
$s\ell-\ell^2-9s-3\ell+13>0$. One can also see this exclusion
directly. With $z$ flexes, the coset itself has
$(s^2-3s+2z)/6$ triples. Mixed triples using two coset points
must use one of at most $s-z$ tangents. The remaining triples use
at least one of the $\binom\ell2$ exterior pairs. This gives
$6t_3\le s^2+3s-4z+3\ell(\ell-1)$, below the violating count
since $\ell(s-\ell)-3s+4+\delta>0$ on these same sizes.

For fixed $a$ write $r(v)$ for the least admissible $j$ above,
using infinity for impossible parts. For a list $d$ of part costs
define $d^*(0)=0$. At positive $V$ take the minimum of $d(V)$ and
$d^*(i)+d^*(V-i)$ over $3\le i\le V/2$. This gives the cheapest
partition by induction on $V$. Use the two lists
$$
 J_*(V)=r^*(V),\qquad
 K_*(V)=\big(4P(r-6)+288\big)^*(V).
$$
The first prices **classes**. The second prices **pieces**.
They share the same total $V$ of retained vertices. At bound
$U=D(a)$ or (1), use the following upper bound on the curve's
contribution:
$$
 \max\Big(\{0\}\cup
 \{96V-K_*(V):\ V>0,\ 6V+6J_*(V)+18\le U\}\Big). \tag{3}
$$
Only one constant 18 has been used, even for multiple classes.

If two complete grids of the same step occur together in a
class, use the [two-circle alternative](fan-labels.md#a-lift-for-two-circles).
The grids account for all $a=2N$ smooth originals on the curve.
For $k'=n-a$ this alternative needs $N\ge8$ and
$(N-k')(k'-1)\le f$. For triples of type PQQ use the integer
height function there for $r$, and only the piece partition
with $V\le N(N-5)/2$. If PPP also occurs the two grids together
are a closed coset, so require $a$ at most the circle cap.
Allow an additional independent piece partition for PPP with
the single-circle bounds at $N$, using the zero-price bound on
its total $6V$ and no contribution for $N<12$. In this entire
alternative omit the expansion condition in (3). Take the larger
of the applicable upper bounds. A curve with only PPP pieces is
already covered by the five models.

The [production calculation](fan_bills.py) uses integer arrays.
It computes every partition up to $D(a)/6$ for the five models.
The value $10^7$ represents infinity. All vertex counts are below
4000, so in an optimal finite partition even taking the largest
necessary label count per part cannot create spurious profit at
this sentinel. More explicitly, $J_*(V)\ge10^7$ fails the pure
budget and $K_*(V)\ge10^7$ gives a negative contribution. Capping
larger costs there is safe because all part costs are nonnegative.
The multiplication before capping uses signed 64-bit integers.

The [independent calculation](audit_fan_bills.py) instead fixes
the part count $t$ and the sum $q=\sum(2j_i-11)$, and maximises
the number of vertices. At fixed individual upper bounds all
totals from $3t$ to their sum occur in the relaxed model. Fewer
parts at the same $q$ with a larger maximum dominate. Both
$(q+11t)/2$ and $2Pq+2(144-P)t$ increase in $t$. The check uses
Python integers, a second height calculation and separate
partitions.

## One scalar for all prices

Use the [incidence argument](threshold-282.md#incidence-bound-and-reserve)
on the family of size at least **twelve**. All its sizes exceed
nine, as required. Take $t=9\sum_C(a_C-t)_+/(a_C-9)$ before
any removal. It depends on the point-curve incidences alone.
For a [block of the certificate](fan_120.csv) let $N$ be its
largest $n$ and $b$ its smallest $m$. At $b=0$ keep every curve.
Otherwise remove one of size $m$. We have $b\ge18$ and $b^2>9N$.
The remaining sizes are at most $\min(m,n-m+9)$ by intersection.
Cauchy and subtraction of the removed term give
$$
 \sum_{\text{remaining }C}\frac{(a_C-t)_+^2}{a_C-9}\le B(t),
 \qquad B(t)=
 \begin{cases}
 N-t^2/9 & b=0,\\
 N-b-b(t-9)^2/(9(b-9)) & b>0.
 \end{cases}
$$

The rows of each block cover from zero to or past the upper
root of $B$. The endpoints are in thousandths. Each row specifies
one $P$ and a positive demand $D$ in sixteenths. Without removal
$D\le H_P(n)$. With removal it is at most $H_P(n)$ less the
upper bound on the removed curve at (1). At that same price
let $c_a$ be the [upper bound](fan_fees.csv) for a remaining
curve of size $a$, using the maximum over applicable $n$ and
zero for omitted entries. The inequalities hold for all the
size cases assigned to the row. In particular (2) gives
$\sum_{\text{remaining }C} c_{a_C}\ge D$.

On the closed interval check for every eligible $a$ with $c_a>0$
that
$$
 t<a,\qquad D(a-t)^2>c_a(a-9)B(t). \tag{4}
$$
At the common $t$, summing contradicts the incidence bound if
$B(t)>0$. For $B(t)=0$ no positive term can occur, which also
contradicts the demand. The [kernel scan](orchard_fan_scan.lean)
uses the endpoints or the vertex of the quadratic. Its auxiliary
slope uses the freedom to evaluate the earlier scalar lemma at
the single reference $N$. The added slope cancels identically at
$N$ by the [demand identity](orchard_fan_bill.lean). There is no
extrapolation to other $n$. The [independent replay](audit_120.py)
maximises $B(t)/(a-t)^2$ by differentiating the quotient. It also
checks a factor $1001/1000$ on the right in (4).

## Verification scope

The [individual report](every-fan-n.csv) covers 7,368 pairs $(n,m)$
in 49 blocks with 204 closed scalar intervals. There are 7,565
positive interval comparisons, or 2,445,018 counting the active
block for each pair separately. The least quotient slack, in
unscaled units, is $39767209/153984240$ at $n=121$. This is slack
in the chosen certificate, not a gap between counts of real lines.
The independent program checks 54,799 curve bounds, including the
reported zeros where they are used.

Run the following commands in the parent of this directory.

~~~sh
python -B triples/verify_120.py
python -B triples/fan_cover.py --write
bash triples/verify_lean.sh
~~~

The first checks this extension, including forward and reverse
label allocations. Its option `--skip-flows` uses the saved columns.
The second is optional and regenerates the blocks, curve fees
and embedded Lean data. The last builds the whole numerical chain
in a new directory.

The [packing lemma](orchard_fan_pack.lean) proves the partition
inequality for arbitrary lists from the two one-step cost bounds
and the final maximum test. The [billing step](orchard_fan_bill.lean)
combines this lemma with the loss calculation, the order-nine
intersection bound and the signed local count. The
[exclusion](orchard_fan_exclude.lean) obtains one incidence
parameter and rules out every row of the appropriate block.
The [entry](orchard_120.lean) joins these alternatives to the
earlier chain. The two numerical scan theorems `certified` and `covered`
are proved by kernel reduction. Applying the result to the
real problem requires the local accounts, admissible parts,
expansion inequalities, cut witnesses and finite cost certificates
in `Inventory` and `Quotes`. The geometry, local price table,
label allocations and the computation of the two cost functions
are outside that kernel reduction.
