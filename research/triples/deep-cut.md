# A lower bound on the loss across a large cubic

For $120\le n\le150$, take any real integral cubic with $m$ smooth
originals, $k=n-m$, and $3k\le m<4k+14$. In a violation, the
[cut loss](threshold-180.md#notation-and-preliminary-cases) satisfies
$$W\ge w(n,m).$$
The [table](deep_cut_base.csv) includes zero bounds. It does not require
that the cubic be largest. At $n=121$ it gives

| $m$ | 91 | 92 | 93 | 94 | 95 | 96 | 97 | 98 | 99 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $w$ | 27 | 60 | 144 | 228 | 315 | 426 | 555 | 657 | 750 |

In particular $L\le n^2-3mk-4-2[3\mid n]-w$ for the six directions
on each pure internal triple. The calculation uses no path counts.

## The two rectangles and the outliers

Write $f=n-4-2[3\mid n]$. Let $e\le f$ count unordered defects, $g$ and
$g'$ ordered defects within the two parts, $B$ twice the number of
triples with two smooth internal points and one outsider, and $O$ six
times the number of triples entirely outside. A singular original is
outside. The [cut identities](defect.md) give
$$W=3(g+g')/2+O+f-e,\qquad B+g=k(m-k+1)-f+W.$$
The loss $W$ is nonnegative and divisible by three. Indeed $f-e$ is
three times the number of triples above the first violating count,
and $g,g'$ are even.

For a positive table entry suppose $W\le w-3$. On the smooth set $A$,
write $d_x$ for the number of partners $y\in A$ with
$\kappa-x-y\notin A$, including the diagonal. The [two
rectangles](uniform.md#a-direct-injection) apply with
$$G=\min(2f,2(w-3)/3),\qquad D=m+k(m-k+1)-f+w-3.$$
In fact $g\le G$ and $\sum d_x\le m+B+g\le D$. Every distinct
failed pair on an exact triple must have its third original outside.
Consequently a translation losing $x$ points of $A$ satisfies
$$x(m-x)\le D,\qquad (x-2k-2)(m-x)\le G.$$
For the entries $M,H$ in this row these imply $x\le M$ or $x\ge H$,
where $2M<H\le m$. Low translations form a finite subgroup by
subadditivity and symmetry. Each is a difference of two members of $A$.

Choose an internal point with at most $\lfloor D/m\rfloor$ failures.
Let $i$ count smooth originals outside its coset of this subgroup. By
composing the two reflections, each such outlier has at least
$H-\lfloor D/m\rfloor$ failures. At most $k+1$ of them escape the
internal defect degree. The table checks
$$
 6(H-\lfloor D/m\rfloor-k-1)>G,\quad (m-5)(m-10)>D,\quad
 4(m-k-4)>G .
$$
The first gives $i\le5$. Set $u=m-i$, $\ell=k+i$. The second gives
$u(u-i)>D$, so the coset is closed under completion. Otherwise each
retained pivot has at most $i$ retained partners completing into $A$.
Thus a retained point and an outlier complete outside the coset. For
each outlier at most $i$ of these partners complete into $A$ and at
most $k$ more can give exact triples with the other originals. Counting
both orders gives $2i(m-2i-k)\le G$. For $2\le i\le5$ this would imply
$4(m-k-4)\le G$, since $(i-2)(m-k-2i-4)\ge0$. Hence $i\le1$.
The column $s$ may lower this bound to zero by the first degree test.

## Keeping the actual failures in the restored configuration

Let $r$ be the number of holes in the coset and $D'$ the ordered
completion failures on the $u$ retained points alone. The [energy
calculation](threshold-249.md#from-low-loss-to-few-holes) and
[complement count](uniform.md#a-direct-injection) give
$$
 9r(u-M)\le6D'+4uM,\qquad D'\ge r(u-r).
$$
Every subgroup translation loses at most $M$ retained points, since
it preserves the coset. In the [restoration argument](quarter.md#two-ways-to-count-the-last-insertions)
keep $D'$ before applying its lower bound. With
$C=u\ell-\ell^2-9u-3\ell+13$, a violation requires
$$C+2D'-(3\ell+3)r\le0.$$
Combining **this same** $D'$ with the energy inequality gives
$$
 9r(u-M-\ell-1)\le4uM-3C .
$$
The coefficient on the left is positive. Let $R$ be the nonnegative
part of the floor of the resulting upper bound on $r$. The table
checks $C>0$ and $C+R(2u-2R-3\ell-3)>0$ for $0\le i\le s$.
Concavity gives the strict inequality throughout $[0,R]$, a
contradiction by the complement count.

## Replaying the arithmetic

Run `python -B triples/deep_cut_base.py` to check the [saved rows](deep_cut_base.csv).
The optional `--write` regenerates this table and its embedded Lean copy by the preceding endpoint
test. The [replay](deep_cut_base.py) instead tries all overlaps and outlier
counts. It checks $ur\le M(u+r)$ and, for every remaining hole count, uses
the original Cauchy inequality
$$u^2r^2(u-M)\le2ru^2D'-(u+r)(D')^2.$$
It evaluates the right side at the largest allowed $D'$ after checking
monotonicity up to that value. This covers 297 size pairs, 289 positive
bounds, 31,029 possible translation losses and 35,807 hole counts.
The arithmetic check is conditional on the cited geometric and group
arguments. It does not alone establish the global threshold.

## Conditional Lean interface

Run `python -B triples/deep_cut_verify.py --lean PATH_TO_LEAN` with
Lean 4.36.0. The verifier compiles only the three independent modules
and replays the Python bounds. The [table](orchard_deep_cut_data.lean)
uses zero outside its stated range. The [kernel scan](orchard_deep_cut_scan.lean)
uses the first endpoint calculation. Python also checks that every
embedded entry agrees with the CSV.

The [entry theorem](orchard_deep_cut.lean) is
`OrchardDeepCut.bound`. Given the displayed size hypotheses and
`OrchardDeepCut.Input n m k W`, it proves
`OrchardDeepCut.target n m ≤ W`. The variant `bound_or_zero` accepts
the input only in range and requires $W\ge0$ everywhere. The constructor
`input_of_cut` supplies the divisibility and size bounds from the integer
cut counts. Its remaining argument is the geometric alternative
`Witness` for each proposed gap. This means either a translation in that
gap passing both rectangles or a coset with the outlier inequality.
In the latter case, once the failure bound forces closure, the input
includes the cross-defect count, the complement bound, the energy counts
and the restoration inequality. The auxiliary theorem
`restored_of_counts` derives the last inequality from the geometric
counts and Melchior's inequality.
