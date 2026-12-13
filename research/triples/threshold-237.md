# A regular quadrilateral and two diagonal allowances at 237

For $237\le n\le239$ write $\delta=2[3\mid n]$, $Q=n-\delta$.
Use the [regular quadrilateral obstruction](ring.md) and the
[linked vertex payments](ring-payments.md) in both systems. The
cover costs at most $91Q-664$ in the mean. At the first six-direction
price the demand is $H_{18}=n^2-192n+1376+191\delta$.
The [entry module](orchard_237.lean) checks the numerical alternatives
including the new large-cubic branch. The
[real reduction](geometry-audit.md) and the lower witness are still
required.

## Overlap on a large cubic

Use $m\ge161$ smooth originals on a fixed integral cubic, $k=n-m$.
As in the [augmented proof](augmented.md), first use the smooth and
uniform estimates. In the other cases take one system at or below
the mean cover cost. The initial elimination uses
$\lceil(730Q-5320)/9\rceil$ through $k=54$, and the available amount
$2(729Q-5316)-U$ at $k\ge55$, where $U=k(m-k+1)$.
Of 222 sizes with $k\ge4$, 93 satisfy the uniform test, 45 fail
the price and 84 remain.

Let $g$ count ordered internal nontriple pairs, $v$ unordered
nontriple cross pairs and $t$ exact triples with one internal and two
exterior vertices. Put $S=mk-2t+g$. Keep the two bounds
$U+g\le S$ and $g+2v\le2(Q-4)$.
Write $D$ for the upper bound on completion failures and $g_0$
for the upper bound on $g$ from the
[initial elimination](orchard_augment.lean).

### Removing just the diagonals that occur

For a translation write $x$ for its loss and $y=m-x$ for its overlap.
In the [two disjoint rectangles](uniform.md#a-direct-injection) the
first uses $y$ rows and the second uses $y$ columns. Apply the same
bound with the auxiliary matrix marking every **off-diagonal**
completion failure. The residual row quota is one. This is
proved in the [off-diagonal lemma](orchard_diagonal.lean).
An off-diagonal failure is an internal nontriple pair or lies on an
exact triple containing two smooth members and one outsider. There
are at most $S-g-v$ ordered pairs of the latter kind, by counting
the remaining $mk-2t-v$ cross pairs. Thus
$$ xy\le D,\qquad (x-2k-2)y\le g,\qquad (x-2)y\le S-v. $$
The last inequality will improve both the lower bound on $S$ and
the upper bound on $g+v$.

Take $M=\min(135-k,\lfloor(m-9)/2\rfloor)$. For $M<x<m-8$ the
first two inequalities with $g_0$ leave 454 overlaps. They satisfy
$$
 175\le m\le188,\quad 50\le k\le63,\quad 47\le y\le81,\quad x>82,
$$
$$
 m-2y\ge26,\quad 4D+600<m^2,\quad D<83(m-83),\quad
 \max(2y,m-\lceil y/2\rceil)\le164.
$$
Use a tighter estimate on the 282 of these overlaps satisfying
$$
 177\le m\le184,\quad 53\le y\le69,\quad
 m-2y\ge39,\quad 4D+768<m^2.
$$
There $D<80(m-80)$. All these restrictions are tested in the
[kernel scan](orchard_diagonal.lean).

### The two class bounds

Use the [labels](labels.md) and [counts at 249](threshold-249.md#incomplete-classes).
Write $u$ for the recognised directions on $j$ paths in one class.
In the general and tighter estimates, respectively, set $\rho=92,82$.
Define
$$ C=\lceil 2(m-7)^2/3\rceil,\qquad C_1=\lfloor3(m-7)^2/5\rfloor+3. $$
We use the alternatives
$$
 3u\le 2j^2,\quad u\le\rho j
 \qquad\text{or}\qquad
 2u\le j^2+3,\quad u\le C.
$$
In the tighter case the second alternative also has $u\le\max(C_1,95j)$
for $j\ge164$. A smaller $j$ already fits the first alternative.

**All orbits complete.** A class uses at most
$\max(2y,m-\lceil y/2\rceil)$ positions by the
[translation argument](threshold-249.md#complete-orbits). The general
rate follows from the [linear bounds](threshold-258.md#different-numbers-of-positions-at-the-two-types-of-pivot).
For the tighter rate, a single full orbit of size $N>144$ would have
$s=m-N$ between 27 and 39. The orbit is closed by the presence of
a triple. Each outsider among the smooth originals has at least
$N-s$ failures, so $s(N-s-k-1)>g_0$ excludes it. Through size 144
the rate is at most $409/5$.

Two full orbits in the tighter case have size at most 78 each. Let
$r$ be the users on the first, and $s$ the distinct users on the
repeated orbit, $w$ of them double. The
[bipartite count](labels.md#5-two-complete-cosets) gives
$$ u\le 3Z,\qquad
 Z=s^2-\lceil(s-w)^2/2\rceil-w-w\max(0,s-72). $$
Counting the possible partners at the first orbit gives $u\le216r$,
as at least six of the 78 positions are excluded by the reflection
test or absent. The kernel checks $134Z\le5904(s+w)$.
These two bounds imply $u\le82(r+s+w)\le82j$.

**All orbits incomplete.** For three different runs or two runs with
one repeated use $(m^2+3)/2$ and $C_1$, respectively. A single run
has length at most 166 in general and 160 in the tighter case. Indeed
take $a=82,79$ respectively. The inequality $D<(a+1)(m-a-1)$
excludes losses strictly between $a$ and $m-a$. In a longer run the
step has loss at most $m-166$ or $m-160$ respectively. By subadditivity
every multiple then has loss at most $a$. The exceptional translation
lies outside this subgroup and could cover at most twice the number
of smooth originals outside the run, less than $y$. Thus the
[rank bound](threshold-252.md#what-intermediate-overlap-does-to-a-class)
gives at most $\lceil3\cdot158^2/4\rceil$ or
$\lceil3\cdot152^2/4\rceil$ respectively.

**One full orbit and two separate runs.** Use $C$. In the tighter
case the [increasing chains](threshold-240.md#two-incomplete-runs)
have $l\le2(m-7)/3\le118$ entries on the two runs. Thus
$4u\le6(l^2-(2l-j)_+^2+3)$. For $j\ge164$ this gives $u\le95j$.
When $2l>j$ use the identity
$$ 225(l^2-(2l-j)^2)=120jl+l^2-(26l-15j)^2. $$

**A repeated orbit with one of the two orbits full.** Write $p,q$
for populations in classes $P,Q',Q'$ and $s=m-p-q$.
If $y>2s$ some translation pair lies inside their union. Since one
orbit is full, either it maps to itself or a translate of one orbit
overlaps the other in at least $\min(p,q)$ places. This includes
the case in which the incomplete orbit maps to itself, since the
full orbit is then preserved too.

If $2(P-Q')=0$ and $y>2s$, then $2\min(p,q)\le y$ as at 249.
Otherwise, outside the involution case,
$$ 4D\ge m^2+3(m-2p)^2-12s^2. $$
When $y\le2s$ we already have $s\ge24$. For $y>2s$ outside the
involution case, either $q\le y$ or $p\le y$. For $p\le y$ the
last display gives $12s^2>600+3\cdot26^2$, or
$12s^2>768+3\cdot39^2$ in the tighter case. In particular $s\ge15$
or $s\ge20$ respectively.

* With $Q'$ complete and $p<q$, a small $q\le y$ also implies
  $p\le y$. Apply $u\le3(p-2)(q-7)+3$ with the indicated lower
  bound on $s$, or $2p\le y$ in the involution alternative.
* With $P$ complete and $q<p$, use $u\le3(q-5)(q-6)$ with
  $q\le\max(y,\lfloor(m-16)/2\rfloor)$, or with $m-21$ in
  place of $m-16$ for the tighter version.

These bounds fit $C$ or $C_1$ respectively. The
[independent comparison](audit_diagonal.py) tests the actual
populations and ordered failures instead of these relaxations.

### Combining the charges

Let $b$ be the number of paths and $M_0$ the total recognised
directions, before exceptions. Put
$$
 (B,\Gamma)=
 \begin{cases}
 (258,14600+150(m-180)) & \text{general},\\
 (\min(278,274+2(m-180)),14565+205(m-180)_+-120(180-m)_+)
     & \text{tighter}.
 \end{cases}
$$
When $b\le B$ we have either $M_0\le\rho b$ or
$M_0\le\Gamma+30b$. Isolate a class exceeding $\rho j$ as at 240.
For $2\rho\le j\le B$ use
$C_j=\min(\lfloor(j^2+3)/2\rfloor,C)$, also taking the minimum
with $\max(C_1,95j)$ in the tighter estimate. The other classes
together have at most $2(b-j)^2/3$ directions. The kernel verifies
$$ 3C_j-90j+\max(0,2(B-j)^2-90(B-j))\le3\Gamma. $$

Set
$$
 H=(x-2)y,\quad T=\max(H,U+\max(0,H-2ky)),\quad
 L=m(m-1)-T,\quad c=8(91Q-664)-8mk .
$$
We have $S\ge T$. Besides $g+v\le Q-4+(S-U)/2$ we have
$g+v\le2S-U-H$. Apply both in the
[cover estimate](threshold-258.md#different-numbers-of-positions-at-the-two-types-of-pivot).
With $\nu$ the uncovered internal directions this gives
$$
 720b+72\nu+70(S-T)\le P
   =\min(10(c+Q-4)-5U-85T,10(c-7T-U-H)).
$$
We have $L\le M_0+8b+3\nu+S-T$. The kernel checks
$$ P<720(B+1),\quad (\rho+8)P<720L,\quad 38P+720\Gamma<720L. $$
Both possibilities for $M_0$ are excluded. The independent partition
calculation, using the integer values of $g+v$ and every path count,
has minimum slack 108, at $(n,k,x,b)=(238,56,119,277)$.

## Reinsertion

All translations now have loss at most $M$ or at least $m-8$.
By $2M<m-8$ the low losses form a subgroup. As in the
[uniform argument](uniform.md#closing-the-coset), choose the coset
of a member with at most $\lfloor D/m\rfloor$ failures. Each outlier
uses at least $m-8-\lfloor D/m\rfloor-k-1$ nontriple partners.
There are at most six outliers, and the coset is closed by
$D<(m-6)(m-12)$. For each possible outlier count $s$ write $u=m-s$.
In the [energy estimate](threshold-249.md#from-low-loss-to-few-holes)
keep the two ordered rectangles between the retained and outside
members. Each outsider has at least $u-s$ failures on the retained
members. The number of holes is therefore at most
$$ V_s=\left\lfloor\frac{6(D-2s(u-s))+4uM}{9(u-M)}\right\rfloor . $$
For each $0\le s\le6$ the kernel tests the two endpoints $0,V_s$
in the [augmented margin](augmented.md) with $\ell=k+s$. The
[direct check](audit_augment.py) visits 16,001 losses and 94,554
outlier and hole counts in the three new sizes. The unrelaxed
energy comparison leaves 59,867 pairs. The direct reinsertion
margin is at least 2,701 and the endpoint margin at least 33.

## Sizes through 160

Apply the [two-system comparison](threshold-243.md#compare-the-two-systems)
with $J_2=182Q-1328$. The least deficit for $150\le A\le160$ is
$9290/139$. The [direct test](check_mesh_range.py) with $143\le A\le149$
and $x\le42$ has margin at least $26683/8778$. The
[Lean proof](orchard_isolated.lean) uses the price exclusion above
the largest remaining size. In particular $(n,A)=(238,150)$ fails
the isolated bound alone and is excluded by the price.

Use first removal size 86 as in the
[remaining incidence comparisons](threshold-243.md#the-remaining-sizes).
Here $k\le153$, $9n<86^2$ and $\Phi\le54$. The conic endpoints
$87,112$ give at least 123 and 1,123 in the first comparison.
The reference 238 transfers $24(238-4)-72=5544$.
The [15 new boxes](bands_scale.csv) use 30 rows. The
[per-size report](every-scale-n.csv) checks 29,058 size cases,
49,266 reserves and 2,172 positive quadratics. The smallest
positive demand in the new block is $67/2$.
