# The numerical exclusion from 252

The [new entry](orchard_252.lean) uses the same conditional statement as at
[255](threshold-255.md). Here we derive the additional three cases
$n=252,253,254$. The proof has two independent changes. A singleton end
pays for a missing ray. A translation with intermediate overlap limits
the size of a class of complete orbits.

## Unused singleton ends

Use the [notation of the ordinary calculation](threshold-255.md#the-stronger-ordinary-center-estimate).
Take the following bonus $\beta$ and single apex rate $c$, retaining
$2D-c$ for each of the two requests at a double apex payment.

| Account | $\beta$ | $c$ |
|---|---:|---:|
| Six directions, $18\le p\le27$ | $G-T+3=r+3$ | $D-3$ |
| Nine-unit cover | $3/2$ | $7/4$ |

The quantities $B,D,F,Q_0,d$ are evaluated with the indicated bonus.
Keep the proposal discount $s$ unchanged and pay the middle cuts by
[the opposite system](credit.md). No parity bonus is used. The
[endpoint check](check_corners6.py) includes the following refinements
to the ordinary argument.

* With $f\ge2$ failures an ordinary center has at most one untouched
  regular neighbor. If there is one, the two failures are adjacent
  and only two edges can transfer a bonus to a neighbor with one
  failure. Such a neighbor requires a triangular side on their common
  edge. With no untouched neighbor allow four transfers. Thus
  $1-fR+\max(G+2\beta,4\beta)+fd\le F$ suffices.
* In the [quadrilateral](threshold-255.md#a-quadrilateral-with-an-a-end)
  with an A end use the same unused-side and single-apex argument at
  the opposite regular corner $Y$. If $Y$ has at most three G neighbors
  and no request, only the three split G case in the six-direction
  count needs more care. Write $C=3+3q+q+r/2+3/2$ for this cost.
  With only one A end, $C+\beta/2\le R$. With two, both propose across
  the two D rays of the failed sector. The two-letter G block accepts
  the unique arrival it can receive. Thus $C-q+r/2+\beta\le R$.

Suppose now that $Y$ has four G neighbors. Use the same cycle
$W,A,B,Z,Y$ as at 255. The checks give
$T+B\le R$, $G-U\ge\beta$ and $2(G-T)\ge\beta$.
The [projective obstruction](pentagon.md) excludes the full cycle.
We are left only with one missing middle ray $t$ at one vertex $w$
of $W,A,B,Z$. Its three exterior neighbors are $v,t,v'$ in order,
with $v,v'$ G. At $t$ the rays to $v,w,v'$ are consecutive.
At least one of the next two flanks is D, since otherwise the only D
rays at this regular D vertex could be $w$ and its opposite.

Choose one D flank, on the side of $v$ after reflection. At $v$ the
order is
$$a,\quad w,\quad t,\quad e,\quad u,\quad b.$$
Here $a$ is the neighbor of $w$ on the cycle sharing the exterior
apex $v$, and $e$ is the D flank at $t$. The four initial rays are D.
The letter $b$ is G because $a$ has a full exterior block, of length
three or four. The singleton $a,v,e$ therefore has a free end $(a,v)$.

Indeed $v$ ends the block at $a$. Its only incident flag there is
on $vb$, proposed to $w$ and rejected since $v$ is isolated at $w$.
At $v$ the next edge on that support is $vt$. This edge is unflagged
since $t$ is D. There is no adjacent conflict here to use $(a,v)$.
If the only conflict is a double, the primary uses the rejecting
end $(w,v)$ as in [the discount rule](ends.md#discounts-on-all-proposals).
There is no rejection at the long block of $a$.

For six directions we must also allow the
[common designation at a double](six.md#paying-the-first-two-types).
When $u$ is G, neither G edge at $v$ has two D apices. When $u$ is D,
there are two singleton supports and only one G edge at $v$. This
gives $8s$ in all, with at most two primary claims and at most one
payment of three at the other end of a double. Even two transfers of
$2s$ fit, since $8s\ge2s+3+4s$. In this case each transfer must
involve one of the two apices of the single G edge. The cover needs
no such double payment.

The end $(a,v)$ identifies the relevant edge of the cycle. At $a$
there is only one D neighbor immediately beside the end letter $v$,
namely $w$. The latter has a unique exceptional neighbor, the special
center. Choose just one flank if both work. No end is spent twice.
Thus the price at $w$, at most $T$ by
[the separated-letter rule](threshold-261.md#two-separated-g-neighbors),
saves $G-T+2s\ge\beta$. This replaces the payment out of $t$ at 255.
The [ray check](audit_stars.py) tests the flank choices and the local
budget. The arrangements and their incidences remain hypotheses of
the numerical proof.

## Prices and the first bounds

Write $Q=n-\delta$, $\delta=2[3\mid n]$. With the notation $y=t_4$,
$X=\sum_{i\ge5}\binom i2t_i$, the nine-unit cover now gives
$$ \overline{J_9}\le377Q/4-692-392y-75X. $$
The exact deduction at four is $785/2$. The unchanged eight-unit cover
works for the [conic comparison](components282.md#a-conic-cap-independent-of-the-older-prices).
For the six-direction account $8R+2F=19H-6$ and
$4(8R+2F)+24R=142H-66$. The off-conic allowance is at most 192 and
the least rich-line margin is 78. The demand for the mean of the
positive parts is
$$ n^2-33n+218-(19n/2-71)p+(32+19p/2)\delta. $$
At price 18 this is $n^2-204n+1496+203\delta$.

On an integral cubic with $m\ge161$ smooth originals let $k=n-m$,
$U=k(m-k+1)$. Keep the [internal nontriple notation](threshold-255.md#eliminate-the-internal-nontriple-count-last).
For $k\le54$ use $g+v\le2(Q-4)$, hence the effective eight-unit price
$84Q-616$. For $k\ge55$ use the stronger elimination there with
$V=2(755Q-5540)-U$. Use the same $W$ and the same uniform cases.
The translation cutoff is $M=128-k$ at 252, $129-k$ at 253 and 254.
We need to prove $\lambda\le M$ or $\lambda\ge m-7$.
The two rectangles of [the uniform proof](uniform.md) suffice except
in 22 cases. In those cases $191\le m\le195$ and
$64\le m-\lambda\le71$.

## What intermediate overlap does to a class

Put $y'=m-\lambda$. Consider a class with one full orbit alone or two
full orbits and no incomplete one. Let $a$ be the number of positions
in those orbits. Translation either maps one of these orbits onto one
of them or sends all of them off their union. In the first case
$y'\ge a/2$. In the second every surviving pair has a source or a
target outside the union, so $y'\le2(m-a)$. In either case $a\le163$.
The [linear rates](threshold-258.md#different-numbers-of-positions-at-the-two-types-of-pivot)
give a price at most 102 per path in such a class. For two full orbits
one also has $u\le3rs\le3j^2/4$ for $u$ recognised directions on $j$
original paths with $r,s$ occurrences of the two types. Every triple
needs two distinct cross pairs, and a cross pair determines its line.

For the other classes use the [integer models](labels.md).
Each class with $j$ paths gives at most $(j^2+3)/2$ directions by
[the increasing chains](threshold-282.md#six-directions-in-a-class).
We can also bound its directions by $C/4$, where
$$ C=3(m-8)^2+12. $$
Here are the four counts establishing this additional restriction.

1. When all orbits in the class are incomplete, concatenate their
   runs on a line, numbering from zero. Each partner stays in its
   run and the partners move by opposite unit steps. Their ranks
   cannot cross each other or the pivot during a path. Thus the
   literal sum of the three positions is constant and the rank of
   the pivot among the three is fixed. Refine the circular class by
   that sum. A triple has positions $1\le i<j'<k'\le m-2$ with both
   gaps at least four. The first rows exclude the endpoints, and the
   arc restrictions are those of the circular class. Subtract $0,3,6$
   from the three positions respectively. This gives three distinct
   increasing integers in $[1,m-8]$ with fixed sum. All six permutations
   are different and sum to the same value. In an interval of $t$
   integers the number of ordered triples of a fixed sum is at most
   $\lceil3t^2/4\rceil$. Indeed sum the $t$ largest values of the
   triangular sequence $1,2,\ldots,t,\ldots,2,1$ of pair counts.
2. With $Q'$ complete of size $N$ and $P'$ incomplete of length $l$
   in the repeated-orbit model $P',Q',Q'$, there are at most
   $\lceil(l-2)(N-7)/2\rceil$ rows. We used $1\le i\le l-2$ and
   $4\le d\le N-4$ with fixed parity of $i+d$. Here $l+N\le m$.
3. In the repeated incomplete run of length $t$, there are at most
   $(t-5)(t-6)/2$ rows by the same two gaps from the ends and
   distance at least four. Here $2t+1\le m$.
4. Two separate incomplete runs of lengths $x\le z$ give at most
   $(x-2)(z-2)$ rows with $x+2z\le m$. This is at most $(m/3-2)^2$
   by increasing $x$ up to $m/3$ at fixed $x+2z=m$.

Multiply each row count in 2–4 by six to get the claimed bound.
The original rate $(3m-33)/5\le111$ also holds after refinement,
since the allocation applies to each subset of triples with its own
assigned paths. Every class with a triple has at least three paths.

## A single large class suffices

Write $b$ for the sum of the path counts and $M_0$ for the sum of
all recognised directions. For $b\le254$ the bounds just obtained give
$$ M_0\le102b\qquad\text{or}\qquad
   444 M_0\le444\cdot38 b+73 C . $$
Indeed a class costing more than $102j$ must have at least 204 paths.
All other classes together then have at most 50, so $3j^2/4\le38j$
suffices for each of them. On the one large class combine $u\le111j$
with $4u\le C$ in proportions $38/111$ and $73/111$. The
[Lean induction](orchard_sparse.lean) proves this implication from a
finite collection of blocks.

For each remaining loss $x=\lambda$ put
$$
 T=\max\{x(m-x)-m,U+\max(0,(x-2k-2)(m-x))\},\quad
 P=5V-80mk-85T .
$$
Then $S\ge T$ by the two rectangles,
$720b+72\nu\le P-85(S-T)$ and $m(m-1)\le S+M_0+8b+3\nu$.
The [finite scan](orchard_augment.lean) gives
$$
 P\le254\cdot720,\quad 110P<720(m(m-1)-T),\quad
 46\cdot444P+720\cdot73 C <720\cdot444(m(m-1)-T).
$$
The two alternatives are therefore impossible. The
[second check](audit_sparse.py) uses every partition of the path count
by dynamic programming, counting the literal sums directly.
It gives at least $5845/12$ spare in the 22 cases. These are integer
label counts and do not involve searching point sets.

We now have $2M<m-7$, so the [coset argument](augmented.md) applies.
Each outlier costs at least $m-7-\lfloor D/m\rfloor-k-1$ internal
nontriple partners, using the upper bound $D$ on total failures.
There are at most five outliers. The closure, hole and reinsertion
checks are unchanged. The [independent pass](audit_augment.py)
over 252–266 uses 54,586 translation tests and 200,631 outlier and hole
counts. The least reinsertion margin is 649.

## Last comparisons

As in the [scaled comparison](threshold-258.md), write
$J_2=\lfloor(377Q-2768)/2\rfloor$. Use $4J_2+Q-4$ for the
available amount in the [direct comparison](orchard_scale_cost.lean).
This time all $154\le A\le160$ fail the payment. At
$148\le A\le153$ and $x\le40$ use the same profile fractions as at 255.
For the [remaining boxes](orchard_scale.lean) use $J_2$ and
$\lfloor J_2/2\rfloor$ in the two size bounds. The earlier bad-pivot
allowance requires $4\Phi\le392$, which holds since $\Phi\le54$.
Take reference $N=\max(n,253)$ and transfer $12(253-4)=2988$.
The 22 new boxes have 64 rows. The [three new rows](every-scale-n.csv)
of the independent size report cover 28,296 size cases, 65,526 reserve
checks and 4,935 positive quadratics. The least positive demand in this
block is $155/2$. The [remaining obligations](geometry-audit.md)
include realizing the block labels, cover inequalities and numerical
input on any violating configuration. The [249 extension](threshold-249.md)
uses different bounds for the two types of orbit.
