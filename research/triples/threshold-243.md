# A separate bound on large classes at 243

The [numerical theorem](orchard_243.lean) now includes $243,244,245$.
Write $\delta=2[3\mid n]$ and $Q=n-\delta$. We keep both systems of
cuts and the [six-direction prices](threshold-246.md#prices), in
particular $H_{18}=n^2-198n+1472+197\delta$. The real incidences
behind the counts and the lower construction are still required.
See the [review guide](geometry-audit.md). The [240 extension](threshold-240.md)
also uses this single-class estimate for the smaller smooth sizes.

## Tightening the cover

At $H=9/2$ in the [paired requests](threshold-246.md) take
$$
 \beta=5/2,\quad B=23/4,\quad D=4,\quad c=35/16,\quad
 2D-c=93/16,\quad \eta=3/8,\quad U+B+c-R=15/16.
$$
Here $\eta=s$ and $G-U=\beta$. In particular the acceptance at a
two-G end next to an exceptional opposite vertex saves exactly the
necessary amount. At three failures we reserve $15/16$ for every
possible double request. With two opposite failures an unused side
still leaves room for four such payments. With four requests use
the same two ordinary apices. The [endpoint calculation](check_paired.py)
checks all 3,648 masks with at least two failed sectors and the
[local replay](audit_stars.py) checks the paired payments at the new
prices as well. The deductions are $729/2$ and $760$ at four and five.
The resulting price is
$$
 \overline{J_9}\le369Q/4-684-360t_4-75X.
$$
For $k\le54$ the effective integer price in the
[augmented estimate](orchard_augment.lean) is
$\lceil(740Q-5480)/9\rceil$. For $k\ge55$ the available amount is
$2(739Q-5476)-k(m-k+1)$.

## Large smooth sets

Use the [intermediate overlap proof](threshold-249.md#a-restriction-from-an-intermediate-overlap)
with $M=130-k$ for the low-loss bound. The [integer test](orchard_density.lean)
for $m=n-k\ge161$, $k\ge4$ has 240 pairs. The uniform hypothesis
holds in 111 and the price alone excludes 64. In the remaining 65
we have $182\le m\le203$, $40\le k\le62$. With the same completion
failure bound $D$ and internal nontriple bound, a loss $x$ strictly
between $M$ and $m-8$ survives the two rectangles in 188 cases.
For these, with $y=m-x$,
$$
 182\le m\le190,\quad54\le k\le62,\quad55\le y\le74,\quad
 4D+1452<m^2,\quad D<(M+1)(m-M-1).
$$
A run of length at least 161 would still generate a low-loss subgroup.
For a retained coset with $u\ge161$ points and $s=m-u$ outsiders
one would have $s\ge\lceil y/2\rceil\ge28$, but $s(u-s-k-1)$ exceeds
the bound for internal nontriples. The [population checks](audit_density.py)
also cover the full and incomplete orbit cases with these new ranges.
In particular $\max(2y,m-\lceil y/2\rceil)\le156$. In the combined
243–251 argument the old bound 159 for this maximum suffices for
the complete-orbit rate $\max(409,3\cdot159-33)/5\le89$.

Let $C=\max(21014,\lceil2(m-7)^2/3\rceil)$. On at most $b\le271$
original paths the total count $M_0$ satisfies
$$ M_0\le89b\quad\text{or}\quad M_0\le C+44(b-205). $$
A class above $89j$ on $j$ paths has $j\ge178$ by $2u\le j^2+3$,
where $u$ counts its directions. For $j\ge205$ at most 66 paths
remain, so $2(b-j)^2/3\le44(b-j)$. Otherwise, with $t=b-j$,
$t-66\le205-j$ and $t\le93$ give
$2t^2/3\le44t+62(205-j)$. Also
$2u\le205^2+3-383(205-j)$. These imply the second alternative.

Use $U=k(m-k+1)$, $T=\max(xy-m,U+\max(0,(x-2k-2)y))$,
$L=m(m-1)-T$ and
$P=5(2(739Q-5476)-U)-80mk-85T$. Keeping the internal nontriples
separate is valid even at $k=54$. The [price test](orchard_density.lean)
gives
$$ P<272\cdot720,\quad97P<720L,\quad52P+720(C-44\cdot205)<720L.$$
As before $720b+72\nu+85(S-T)\le P$ and $L\le M_0+8b+3\nu+S-T$,
excluding both alternatives. The independent partition calculation
has minimum margin $3047/6$. The [reinsertion check](audit_augment.py)
tests 12,588 losses and 61,585 pairs of outlier and hole counts.
The energy test retains 42,666 pairs. The original and relaxed
reinsertion margins are at least 4,586 and 571 respectively.

## The smooth sizes 143 through 150

Use the [two-system payment](threshold-258.md#reducing-the-smooth-cap-to-155).
For a largest smooth size $A$, put $k=n-A$, $J_2=\lfloor(369Q-2736)/2\rfloor$,
$$
 W=9A+\begin{cases}51&A<148,\\21&A\ge148,\end{cases}
 \qquad d=9(W-120),
$$
$$
 R=(4J_2+Q-4-8Ak)W-1080A(A-1)-dk(A-k+1).
$$
For $A<148$ the rate $(3A-23)/5$ covers all models, including
the smaller ones in [the allocation](check_six.py).
Write $O$ for the number of pure exterior directions and $\nu$ for
the pure interior directions without a long-path assignment on this
curve, each in one system. The coefficient $36W/5-3240$ of $\nu$
is at least $d/2$ since $W\ge1200$. Thus the [sharper payment](orchard_scale_cost.lean)
is $\overline O+\overline\nu/2\le R/d$. All $151\le A\le160$
give $-R/d\ge815/21$.

Suppose $143\le A\le150$ and $x\le42$ for the smooth exterior size
on other integral cubics. Use the [mixed account](mixed.md) at price
18 independently in each system. On the largest curve retain the
classes supplying the excess. Let $j$ count their chains, $w$ their
recognised directions after the exception deduction, and $M_0$ the
count before it. We may use $j=w=M_0=0$ when the excess is zero.
With $Y$ the pure interior recognitions on the other positive curves
and $e'$ their excess, we have
$$
 w+4j+Y+O\le Z=n^2-3Ak-4-\delta,\qquad Y\le\nu,\qquad
 7e'\le7Y+12O .
$$

### Split off one class

For each class with $t$ chains and $u$ directions, $3u\le2t^2$
as in [the two-orbit argument](threshold-249.md#complete-orbits).
The same grouping by runs and literal sums works for chains since
a [join](chains.md#when-two-paths-have-a-common-end) preserves the
sum at the shared column. The order of the three positions cannot
change there. Each chain supplies just one entry in its class.

* If the only orbit is complete, its coset is closed under completion
  by the presence of a triple. For its size $s$ the
  [augmented margin](augmented.md#an-inequality-on-the-enlarged-real-configuration)
  with $r=0$ and $\ell=n-s$ must be nonpositive. It is positive for
  every $129\le s\le150$. Hence $s\le128$ and $5u\le361t$.
* For [incomplete classes](threshold-252.md#what-intermediate-overlap-does-to-a-class)
  use $4u\le3(A-8)^2+12$. With two complete orbits of size $s$,
  the two members on the repeated orbit are at cyclic distance at
  least four. The number of their unordered pairs is at most $s(s-7)/2$.
  Thus $u\le3s(s-7)$ with $s\le\lfloor A/2\rfloor$.

Consequently either $2u\le147t$ or $t\ge111$ and
$$ u\le C_t=\min\left(
   \left\lfloor\frac{(W-120)t}{15}\right\rfloor,
   \max\left(\left\lfloor\frac{3(A-8)^2+12}4\right\rfloor,
   3\lfloor A/2\rfloor(\lfloor A/2\rfloor-7)\right)\right). $$
When a class exceeds the first rate isolate it and apply the
quadratic bound to all other classes together. This yields
$2M_0\le147j$ or $3(M_0-C_t)\le2(j-t)^2$ for some $111\le t\le j$.

### Compare the two systems

Choose $D_0$ to be the largest integer strictly less than
$2H_{18}-Z-17R/(7d)$ and put $J=\lfloor(Z-D_0-1)/44\rfloor$.
The [kernel check](orchard_isolated.lean) gives $67J\le2D_0$ and,
for $111\le t\le J$,
$$ C_t-40t\le D_0,\qquad 3C_t+2(J-t)^2-120J\le3D_0+2. $$
Thus $w-40j\le D_0$. For $j>J$ use $w\le Z-4j$. Otherwise the
low rate suffices or we maximize the convex quadratic in $j$ at
$t$ and $J$, using integrality at the upper endpoint.

Substituting half the pure budget into the excess gives
$$
 w-18j+e'\le (Z+D_0)/2+Y/2+17O/14.
$$
After averaging, $H_{18}\le(Z+D_0)/2+17R/(14d)$, contradicting
the choice of $D_0$. The [direct check](check_mesh_range.py) takes the
smallest required bound at these endpoints, with minimum margin
$1285/3762$. The [independent computation](audit_chain_range.py)
keeps every possible chain count through 244 and optimizes over
integer partitions, with $Z-22j$ for the remaining counts. Its
minimum margin is $224120/8589$ at $(n,A,j)=(244,144,172)$.

## The remaining sizes

Use the [earlier incidence proof](threshold-258.md#the-remaining-interval-comparisons)
with first removed size 86. The [conic comparison](components282.md)
still works since the endpoints $a=87,112$ in its first interval
give at least 123 already at $n=243$. The second-size comparison
needs only $A>9$, $a'\ge42$. Here $k\le159$ and $9n<86^2$, so all
the repeated-path and residual bounds hold with $\Phi\le54$.
Transfer $18(244-4)=4320$ at reference 244. The [18 new boxes](bands_scale.csv)
have 48 rows. The [per-size audit](every-scale-n.csv) gives 29,058
size cases, 62,064 reserve checks and 3,543 positive quadratic
comparisons in the three sizes. Its least positive demand is $79/10$.
