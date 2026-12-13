# A quarter-size complement at every scale

Let $A$ be all $m$ original smooth points on a specified real integral
cubic. Count all other original points, including a possible singular
point, in $k$. Write $n=m+k$ and $F(n)=\lfloor n(n-3)/6\rfloor+1$.

**Claim.** We have $t_3\le F(n)$ whenever
$$m\ge70,\qquad k\ge1,\qquad m\ge4k+14.$$
The case $k=0$ follows separately for $m\ge17$ from the
[smooth argument](cubic.md). These bounds apply to the chosen cubic
without a maximality hypothesis. No range of $n$ is enumerated.

## Making the low translations a subgroup

Assume a violation. At most $n-4$ unordered pairs lie on lines other
than exact triples, by subtracting $3t_3$ from $\binom n2$. On $A$
use the two symmetric matrices of [the rectangle argument](uniform.md).
Let $d_x$ count completion failures in row $x$, including the diagonal.
Let $g_x$ count distinct internal defective partners. Then
$$
 d_x\le k+1+g_x,\quad
 \sum g_x\le2(n-4),\quad
 \sum d_x\le D_0=m(k+3)+2k-8.
$$
The two disjoint rectangles give, for any translation of loss $x$,
$$x(m-x)\le D_0,\qquad (x-2k-2)(m-x)\le2(n-4).$$

We have $m^2-4D_0-60=(m+2)(m-4k-14)\ge0$. Thus $2x\le m-8$ or
$2x\ge m+8$. In the latter case $x\le m-6$ would give
$(m-x-6)(x-2k-11)\ge0$, contradicting the second rectangle bound
after expansion. Thus high loss is at least $m-5$. Low loss is
symmetric and closed under addition since two low losses sum to at
most $m-8$. This gives a finite subgroup, each of its translations
being a difference of points of $A$.

Choose an original $a$ with $d_a\le k+3$, possible since
$D_0<m(k+4)$. For any $b$ outside its coset, loss of the translation
$b-a$ is at most $d_a+d_b$ by composing two reflections. Thus
$g_b\ge m-2k-9$. If there are $s$ such outliers, charge their rows
and then the transposes of the same rows. The only double charges
are distinct outlier pairs, giving
$$
 s(m-2k-9)\le2(n-4),\qquad
 2s(m-2k-9)-s(s-1)\le2(n-4).
$$
The first inequality gives $s\le4$ and the second $s\le2$.
Put $u=m-s$, $\ell=k+s$. Unless the coset is closed under
completion, for each retained pivot at most $s$ retained partners
can complete into $A$, giving $u(u-s)>D_0$ failures.

## Using the actual number of holes and failures

Let $r$ be the number of holes in the coset. Write $D$ for the
ordered failures of the $u$ retained originals considered on their
own. Their completions stay in the coset. Each outlier and the
retained set contribute at least $u-s$ failures in each order. Hence
$$
 r(u-r)\le D\le D_0-2s(u-s)\le
 \min\{u^2/4,\ u(\ell+3)+2\ell-8\}.
$$
Here the lower bound is the [complement identity](uniform.md#a-direct-injection).
Also $u\ge68$ and $4\ell\le u-4$. Every translation in the subgroup
loses at most $M=\lfloor(m-8)/2\rfloor\le u/2$ retained originals.

Count the additive energy $E$ of the retained set by
[differences and sums](threshold-249.md#from-low-loss-to-few-holes).
For a translation losing $x$ points its squared overlap satisfies
$(u-x)^2\le u^2-(2u-M)x$. Summing over $u+r$ translations and using
$\sum x=ur$ gives $E\le u^3-ur(u-M)$. The ordered pair sums have
total multiplicity $u^2-D$ on the $u$ retained completion labels and
$D$ on the $r$ missing ones. Cauchy on the two parts gives
$r(u^2-D)^2+uD^2\le urE$, also valid at $r=0$. Thus
$$u^2r^2(u-M)\le 2ru^2D-(u+r)D^2.$$

**Density estimate.** We have $7ur\le20D$. For $20r\le13u$
this follows from $D\ge r(u-r)$. Otherwise, with $X=ur$, the energy
inequality gives $10X^2-40XD+33D^2\le0$ since $2M\le u$. Now use
$$
 400(10X^2-40XD+33D^2)=(7X-20D)(569X-660D)+17X^2.
$$
In particular $7r\le5u$.

## Two ways to count the last insertions

For $1\le\ell\le11$, the density estimate and the linear upper bound
on $D$ first give $r\le40$. Then $r(u-r)\le D$ gives $r\le21$.
Use the [deletion and insertion bound](uniform.md#reinsertion),
charging all $\ell$ insertions even where only $k$ can supply a chord.
It gives
$$6(F(n)-t_3)\ge 2\ell(u-\ell-18)-4+r(u-r-6\ell-12)>0.$$
Indeed $u-\ell-18\ge39$, and a negative coefficient of $r$ costs
at most $21(21+6\ell+12-68)$.

For $\ell\ge12$, [restore the entire coset](augmented.md#an-inequality-on-the-enlarged-real-configuration)
before applying Melchior. Retain $D$ in the triple count. In the
notation there we have $6b=u^2-D-3z+2f$. The same counting gives
$$
 2(n(n-3)+2-6t_3)\ge
 P=u\ell-\ell^2-9u-3\ell+13+2D-(3\ell+3)r .
$$
The constant part $P-2D+(3\ell+3)r$ is at least $3u-167>0$ by
$(\ell-12)(u-\ell-15)\ge0$. This suffices if $7u\ge30\ell+30$.
Otherwise the following identity gives strict positivity.
$$
\begin{aligned}
560P={}&5\big((u-68)(17u+8)+2224+(u-4-4\ell)(39u+28\ell+56)\big)\\
 &+8(5u-7r)(30\ell+30-7u)+56(20D-7ur).
\end{aligned}
$$
Both cases contradict a violation, for which $6t_3>n(n-3)+2$.

[The Lean file](orchard_quarter.lean) checks the numerical implications,
the strengthening of the older uniform range and the accounting in
the restored configuration under its displayed hypotheses.
[The earlier matrix proof](orchard_losses.lean) checks the two
rectangles and the complement count. The group interpretation,
energy count, geometric insertions and Melchior step are mathematical
inputs. This regional result is independent of the global threshold
certificate.
