# Paying for the actual pivots on the secondary curves

Use one integral cubic $C$ with the largest smooth size $A$, write
$k=n-A$, and keep the [mixed notation](mixed.md). We assume
$222\le n\le224$, $120\le A\le140$, $x\le42$. The
[Lean calculation](orchard_joint.lean) uses these inequalities on
the same two systems. The real group law, the construction of the
strips and their labelling are geometric inputs.

## How much can the other curves contribute?

In one system keep the positive excesses at 18. On $C$ use $j$
chains and $w$ adjusted directions. Both may be set to zero if
the excess is zero. On the other curves let $e$ be the sum of
these excesses. Use $O$ for the pure exterior directions, $Y$ for
the pure interior directions recognised on these other curves,
and put $T=Y+O$. Then
$$
 w+4j+T\le Z=n^2-3Ak-4-\delta,\qquad 7e\le12T,
 \qquad\delta=2[3\mid n].
$$
For the smaller $A$ we can improve the second inequality by
using the distinct pivots on each contributing curve $D\ne C$.

Let $s$ count exterior smooth originals on $D$. The
[profile bound](mesh.md) vanishes through 41, and Bézout gives
at most nine common smooth originals. Thus $33\le s\le42$.
With $i,o$ distinct pivots of chosen chains on the two parts,
$j_I,j_O$ corresponding chain counts, $t$ recognised mixed
triples, $b$ exceptions and $z$ ends at exterior pivots on pure
exterior triples, we have
$$2t\le io,\qquad 2t\le7j_O+z+b.$$
Indeed every cross pair of a recognised triple uses **two
selected pivots**. There are two such pairs per mixed triple.
The other inequality counts the actual ends as in the
[mixed proof](mixed.md#counting-end-positions).

Multiply both bounds by $3/2$. The exception cost $6b$ suffices.
In addition to pure recognitions charge $3z/2$ to the pure
exterior triples incident with these ends. The sum of these two
kinds of charge over all $D$ is at most $T$. A triple with an end
cannot be recognised on any curve and has at most four inward
rays, even across different curves. The remaining excess on $D$
is at most
$$
 (3io+21j_O)/2-18(j_I+j_O)
 \le 3io/2-18i-15o/2\le6s-162 .
$$
For $i\le5$ the last expression before the bound is nonpositive.
Otherwise use $o\le s$ and $i\le9$.

Independently the [upper hull](curves_mesh.csv) gives
$e_D\le40s-1296$. This follows at every smooth size $a_D$ from
42 to 51 by the checked bound $w_D-18j_D\le40(a_D-9)-1296$.
If there are $t_0$ positive secondary curves with total exterior
population $S_0$, then
$$
 21e\le10T+500S_0-15876t_0 .
$$

For $120\le A\le132$ we have $90\le k\le104$. Two distinct
secondary curves share at most nine exterior originals. By Cauchy
on the incidence multiplicities,
$S_0^2\le k(S_0+9t_0(t_0-1))$.
For $t_0>0$, compare $S_0(S_0-k)$ with
$33t_0(33t_0-k)$ when $33t_0\ge k$, and use the trivial bound
otherwise. This gives $(1089-9k)t_0\le24k$, hence $t_0\le16$.
For each integer $l=1,2,3,4$ sum $(d-l)(d-l-1)\ge0$ over the
$k$ exterior points of incidence multiplicity $d$ to obtain
$$ 2l S_0\le k l(l+1)+9t_0(t_0-1). $$
Together with $S_0\le42t_0$ these bounds yield
$$ 21e\le10T+500k-34000. \tag{1} $$
Lean checks all 255 pairs $(k,t_0)$. The independent audit
minimises collisions using adjacent multiplicities and prices
every feasible sum, including all partial families.

## A simultaneous bound on the number of chains

For $133\le A\le140$ use the [two pivot prices](threshold-258.md#different-numbers-of-positions-at-the-two-types-of-pivot)
with the [opposite-cut cover](opposite.md). In one system keep
$S,g,v,b$ as in that estimate. A direction counted in $Y$ has
a pivot in the original interior of a path on a different integral
cubic. It uses a member of $I$ distinct from the pivot. Each such
path has only eight positions for these directions and the internal
mates of mixed directions combined. None of these positions is
counted as an uncovered partner or on a path on $C$. Therefore
$$8J\ge8Ak+9S-g-v+72b+9Y.$$
We use $j\le b$, $S\ge U+g+O$, $U=k(A-k+1)$,
$g+2v\le2(Q-4)$, $Q=n-\delta$. Write $J_2=173Q-1262$ for the
bound on the sum of the two cover prices. It follows that
$$
 72\bar j+9\bar T\le P=4J_2+Q-4-8Ak-9U . \tag{2}
$$
Here bars denote the mean. Neither inequality requires the same
chains or the same cost in each system.

## A pair of full orbits restricts the other classes

If present take a largest pair of complete orbits $P_1,Q_1$ of
order $N$ used by one class. They lie in different real components
by the [projection argument](../../docs/descent/oval-review.md). The step subgroup
$H$ lies in the identity circle. Put $s=A-2N$.

**Every step used by a recognised triple preserves components.**
Choose a pivot on the odd component of the triple. Its projection
involution preserves components, by parity of intersection with
a line. Their images are disjoint closed intervals in the pencil.
A step switching components would alternate between them for
six consecutive columns. Thus the common unsigned step stays in
the identity component. This argument uses the pivot strip at
that triple and applies to the whole class.

Consider any other class that does not itself use a complete pair.

* If its step belongs to $H$, all orbits meeting the pair are
  complete inside it. At most one of those orbits can participate,
  by the [three-coset obstruction](labels.md#why-three-distinct-cosets-cannot-have-two-complete-ones-here).
  Thus the class uses at most $N+s=A-N$ positions.
* Otherwise adjacent positions in a run or a full orbit cannot
  both belong to $P_1\cup Q_1$. There is only one of these cosets
  on each component. Count positions inside by the intervening
  positions outside, with one extra at each of at most three run
  ends. The total is at most $2s+3$.

Write $u$ for recognised directions in a class on $i$ chains.
We use $3u\le2i^2$ in general, $2u\le i^2+3$ for classes without
a complete pair, and the following three alternatives.

1. If there is no pair of order at least 45, use $u\le44i$
   for every pair by [the two-cycle checks](check_ranked.py).
2. For $45\le N\le50$ all other classes without a pair use at
   most $\max(A-N,2s+3)\le103$ positions. The [earlier linear
   bounds](check_six.py) give $u\le58i$ there. Pairs through
   order 50 have rate at most 50. Thus all classes have rate
   at most 58.
3. For $N\ge51$ the other classes without a pair use at most
   89 positions, giving rate at most 49. A different complete
   pair of order $M\le N$ has $M\le38$. Indeed, if its subgroup
   is not contained in $H$, each intersection with the old
   coset on its component has at most $M/2$ points. This needs
   $M\le s\le38$. A proper subgroup of $H$ gives
   $M\le N/2\le35$. With the same subgroup, differing on either
   coset would require at least $N$ more points. If both cosets
   agree, adjacency on the oval fixes the step up to sign, so
   this is the same class. Every remaining pair thus has rate
   at most 38.

## The two prices on a single class

Use the [rank model](ranked.md) at $a=\max(A,130)$. The zero-hole
exclusion for a single closed orbit of order 120 through 185 still
holds at these sizes. All classes have $15u\le r(a)i$. In addition
use $u\le p i+I_a$ at the following prices.

| $a$ | 130 | 131 | 132 | 133 | 134 | 135 | 136 | 137 | 138 | 139 | 140 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $p$ | 38 | 38 | 38 | 38 | 38 | 32 | 32 | 32 | 32 | 32 | 32 |
| $I_a$ | 4470 | 4580 | 4730 | 4840 | 5000 | 6120 | 6350 | 6410 | 6640 | 6700 | 6940 |

Both [directions](check_ranked.py) of the [integer flows](audit_ranked.py)
are checked on the same models as at 225. The budget available in the
actual mixed sum still uses 18 per chain. The other prices only give
upper bounds on $w-pj$.

Let $H=H_{18}=n^2-186n+1352+185\delta$. Define $D$ to be the
largest integer strictly below the bound in the last column.

| $A$ | $p$ | Strict bound for choosing $D$ |
|---|---|---|
| 120–132 | 38 | $(21H-10Z-500k+34000)/11$ |
| 133–134 | 38 | $(1071H-198Z-182P)/873$ |
| 135–140 | 32 | $(36H-7P)/36$ |

Set $J_*=\lfloor(Z-D-1)/(p+4)\rfloor$. When $j>J_*$ use
$w+4j\le Z$. Otherwise drop nonpositive classes only from the
estimate on $w-pj$. Any positive one has at least 49 chains.
For zero, one or uniformly low-rate classes the checks are
$0\le I_a\le D$ and $(58-p)J_*\le D$.

With at least two positive classes use the first or third
alternative above. In the first choose any one of the classes
first. In the third take the large pair first if positive,
otherwise any one. In the first case both groups satisfy the
general bounds and $u\le44i$ or $2u\le i^2+3$. In the third
case the other classes satisfy the general bounds at rate 49
and $u\le38i$ or $2u\le i^2+3$. These bounds persist under
addition because each nonempty term has at least 49 chains.
As at [225](threshold-225.md#one-distinguished-class), each
remaining bound after subtracting $p$ per chain is nondecreasing
above 49. Test all splits $i+(J_*-i)$ with each part at least
49. The [Lean comparison](orchard_joint.lean) proves $w-pj\le D$.

The first row uses (1) and $w+4j+T\le Z$ with weight $10/21$.
The second uses weight $22/119$ there and $208/17$ times (2)
divided by 72. These weights pay $12/7$ on $T$ and leave price
38 on the remaining part of $w$. The last row uses 14 times
(2) divided by 72, since $14/8\ge12/7$. In every case this proves
$\overline{w-18j+e}<H$, contradicting the six-direction demand.
