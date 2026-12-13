# A folded pencil at an intermediate translation

The [extension to 222](threshold-222.md#a-dominant-smooth-cubic)
gives the variable gap and the common bounds used for both ranges
in the current Lean module. Here we give the original estimates.

Use $225\le n\le227$, $m=n-k$ smooth originals on one integral
cubic and the [translation bounds](uniform.md). In this argument
$D$ is an upper bound on ordered failures of completion
$(u,v)\mapsto\kappa-u-v$. Let $d_u$ count failures in the row of $u$.
The ordered internal nontriples satisfy $g\le446$. In each row
$d_u\le1+k+g_u$, since the diagonal costs at most one and each
exterior point can supply at most one missing mate on an exact triple.
Failure counts include the diagonal here.

At an intermediate loss $x$ set $y=m-x$. The
[Lean scan](orchard_peak.lean) gives
$$
 167\le m\le178,\qquad x\ge102,\qquad D<101(m-101).
$$
Define
$$
 h_0=\max(2m-201,m-\lceil y/2\rceil),\quad
 R_3=\max(1125,13m-1113),\quad
 R=\max(r(h_0),R_3),
$$
where $r$ is the [rank price](ranked.md) and $130\le h_0\le185$.
For each class on $j$ **original paths** we prove $15u\le Rj$
for the $u$ recognised directions, before any joining. This is the
class input of the [folded comparison](orchard_fold.lean).
The [independent calculation](audit_fold.py) uses the original
populations without the final relaxation to the sum of two sizes.

## A step with many occupied positions

A translation of loss $l$ has $l(m-l)\le D$, so $l\le m-102$
or $l\ge102$. Call these losses low and high. The difference of
two originals has loss at most the sum of their two row failures.
Indeed compose the completion reflections in their rows. At most
the first row's failures and the inverse images of the second
row's failures are lost.

Use the [class labels](labels.md). Let $A$ be the total number of
positions on participating full step orbits and participating runs
of incomplete orbits, counting each once. For $A\le h_0$ the ranked
bound suffices, with the [zero-hole exclusion](ranked.md#where-the-two-restrictions-enter)
on a complete orbit used alone. Suppose $A>h_0$. The step loses at
most $m-A+3<102-(m-102)$ since there are at most three runs.
By subadditivity every multiple has low loss. The step subgroup $H$
is finite, since these translations are differences of originals.
Write $N=|H|$. On any coset of translations modulo $H$, high or low
is constant. Adding one step cannot cross the gap in either direction.

Let $s$ count smooth originals outside the participating **orbits**.
Then $s\le200-m$ and $2s<y$. The translation of loss $x$ is high,
so it cannot preserve one of the orbits. It sends at least one
participating orbit to another, because pairs using an outsider
account for at most $2s$ survivors. This excludes a single orbit.
All differences between the two orbits it connects have high loss.

## Two distinct orbits

Write the multiset as $P,Q,Q$ with populations $p,q$. In matching
$\min(p,q)$ disjoint pairs of rows between them each costs at least
102. Thus $\min(p,q)\le m-102$, by $D<101(m-101)$.

If $q\le m-102$ and $Q$ is incomplete, use the
[repeated-run models](ranked.md#why-these-certificates-suffice)
with $2q+1\le h_0$. If $Q$ is full then $p\le q$, so $A\le2q$.
It remains to consider $q>m-102$ and $p<q$. The $q-p$ unmatched
rows of $Q$ each lose at least $q-p$ when paired with $Q$,
since all completions belong to $P$. An outsider completing with
$Q$ has its image outside both orbits since $\kappa=P+2Q$ in the
quotient. Thus each outsider row loses at least $q-s$. The row
sets are disjoint, giving
$$ D\ge102p+(q-p)^2+s(q-s)\ge101(m-101). $$
For the last inequality put $d=q-p$. Four times the middle expression
equals
$$204m+2s(m-102-3s)+2sd+(2d-51)^2-2601.$$
Use $s\le33$ and $167\le m\le178$. This proof includes the
involution case.

## Three distinct orbits

Write the populations in decreasing order $a\ge b\ge c$. Put
$v=b+c$, and let $T=u/6$ count the actual triples. At most one
orbit is full by the [projection argument](labels.md#why-three-distinct-cosets-cannot-have-two-complete-ones-here).
A full orbit, if present, has the largest population. Consequently
$$T\le(b-2)(c-2),\qquad 4T\le(v-4)^2.$$
The two smaller orbits use interior positions of the two specified
incomplete runs. A pair of positions determines its triple.
For $T\le1800$ use $2u\le j^2+3$ for $3\le j\le149$ and
$u\le10800$ for $j\ge150$. Thus $u\le75j$. We may assume
$T>1800$, giving $v\ge89$, $b\ge45$ and $a+s=m-v\le v$.
In particular $s\le c$.

Some difference between two of these orbits must have low loss.
Otherwise the means of the row failures in any two of the orbits
sum to at least 102. Multiply the three inequalities by
$(a+b-c)/2,(b+c-a)/2,(c+a-b)/2$ respectively. They are nonnegative,
so $D\ge51(m-s)>101(m-101)$.

On the other hand, some difference is high. Thus the three orbits
cannot be a translate of a subgroup of order three in the quotient,
as then the two nonzero differences are negatives and have equal
loss type. In particular at most one orbit $P$ satisfies $3P=\kappa$.
Two such equalities and the sum relation would give exactly that
order-three translate.

At least one of the two larger orbits therefore has its self-pairs
completing outside all three. In a row from this orbit the self-pairs
cost at least its population minus $s$. Completions between the
other two orbits in the same row cost at least the difference of
their populations. Either way the row loses at least $a+b-c-s$.
If $a+b\ge119$, this costs at least $238-m-k-1\ge10$ internal
nontriples at each of at least 45 points. That contradicts $g\le446$.
Hence $v\le a+b\le118$.

### Averaging over one low difference

For a low difference between participating orbits, every translate
by $H$ has at least 102 surviving positions. Sum over the $N$
translations. This counts each ordered pair of originals in the
specified difference coset exactly once, giving a sum of products
of the orbit populations. At most two of the three participating
orbits map to participating orbits. All three would give a
three-cycle, already excluded.

* For a single internal image the sum is at most $ab+2as$.
  This is at most $2ab+2cs$ since
  $2s(a-c)\le2c(a-c)\le a^2/2\le ab$.
* For a transposition of populations $i,j$ with remaining size $l$,
  the bound is $2ij+2ls$. For a chain through the middle size $i$
  it is $(i+s)(j+l)$. Indeed the unmatched source and target
  populations bound the products using outsiders. An outsider
  mapping to an outsider instead costs at most $s$ times its
  population and can be included in the same bounds since $s\le c$.
  Taking the largest expressions with $a\ge b\ge c\ge s$ gives
  at most $2ab+2cs$ in either case.

We obtain $51N\le ab+cs$. This uses the sum over a coset of
translations and does not require any individual orbit to have
102 members.

### The width in the pencil

Choose a pivot orbit on the odd component, or any orbit in the
one-component case. There is such a pivot in a collinear triple
by intersection parity. The
[projection proof](../../docs/descent/oval-review.md#projection-and-the-two-grids)
applies to the full theoretical grids. The identity component is
a circle since the step has large finite order. The involution at
the pivot preserves components. A step changing components could
not give six consecutive columns, because their directions would
alternate between disjoint intervals. Thus the step preserves
components and the choice of pivot orbit works for the entire class.

The two other grids are exchanged by the involution and are distinct.
In the pencil there are $N$ theoretical directions. At least $b$
are occupied, by using the more populous of the two partner orbits.
The direction of a point on either grid determines it within that
grid. In mesh coordinates the order of one grid's preimages is
$\alpha,\alpha-1,\alpha+1,\alpha-2,\alpha+2,\ldots$ up to reversal.
The interior differences are $(-1)^i i$ for $1\le i<N$. Hence at
most two have unsigned difference the fixed step modulo $N$.
Allow one more for the wrap.

On a path of $L$ columns, at least $L-4$ of the $L-1$ successive
gaps therefore contain a missing theoretical direction. The gaps
are disjoint because the columns are consecutive in the actual
pencil. A recognised column is interior, so there are at most
$L-2\le N-b+2$ such columns. With $l$ original paths at the other
two orbits together this proves
$$ T\le (N-b+2)(j-l),\qquad 4T\le l^2 .$$
The latter bound counts pairs of paths at different partner orbits.

Put
$$
 G=\max\left(1,2+\left\lfloor
 \frac{4(m-51)v-4v^2+(185-m)^2}{408}\right\rfloor\right).
$$
Then $N-b+2\le G$. Indeed the numerator minus $8(ab+cs-51b)$
is $8(118-a-b)(b-c)+(185-m-2(b-c))^2$. Combine $4T\le l^2$
and $4T\le(v-4)^2$ to get $4T\le l(v-4)$. This gives
$$ T(v-4+4G)\le G(v-4)j .$$
For all 360 pairs $167\le m\le178$, $89\le v\le118$, the
[kernel calculation](orchard_fold.lean) verifies
$90G(v-4)\le R_3(v-4+4G)$. Thus $15u\le R_3 j$ as required.
