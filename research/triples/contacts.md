# Contacts on a fixed cubic

Assume the [geometric setup](geometry-audit.md) for a violation. Fix an integral cubic $C$ with $m$ smooth originals and at least one original point off the curve. Write $I$ for those $m$ points. As before, the remaining $k=n-m$ include any singular original. Use the [two cut systems](six.md) and the same paths with six or more columns. The following observation only concerns paths **already known to lie on $C$**.

## Two inward rays

At a pure exact triple in $I$, a pivot is available if some such path on $C$ at the pivot contains the column. Accept both original ends. Choose an original interior in preference to an end and break any remaining tie once. In the dual picture the vertex is regular. A chosen occurrence has an inward ray through the vertex leading to a G neighbor, including when the vertex is D. At an interior either inward ray works.

**Any two available pivots give the same step up to sign.** Rotate or reflect the six rays so the chosen inward rays on supports $p,q$ have distance one or two. They cannot be opposite. Denote the third support by $r$. The [one-sided strip](../../docs/descent/one-sided-strips.md) includes both first rows at the initial edge, with the [shifted triples](../../docs/descent/merging-research.md#steps-and-labels) on the two sides. For example if the triangle on the $p$ edge uses the ray on $q$ at the initial vertex, its opposite side $z$ is on the next central column at $p$. At the triangle apex the supports are $q,z$ and a first row $t=p\pm h_p$. Hence $t+q+z=\kappa=p+q+r$ and $z=r\mp h_p$. All supports used in these sums are smooth. A singular point on an integral cubic has no line through two further distinct points of the cubic.

* At distance one the sector is triangular. Its opposite side is the same for both edges. It belongs to both $r\pm h_p$ and $r\pm h_q$.
* At distance two, the intervening ray is on $r$. Both adjacent sectors are triangular because their outer edges lead to G vertices. The neighbor on the middle ray belongs to both triangles and is regular since it is adjacent to a G neighbor. Its supports are $r,x,y$ with $x=q\pm h_p$ and $y=p\pm h_q$. Subtract $p+q+r$ from $x+y+r$.

This also covers three alternating inward rays. In particular no deep pivot, common good hexagon or crossing of different cubics is required for this step. [The group proof](orchard_contacts.lean) takes the two sector incidences as hypotheses and works with torsion. The relation with the real arrangement is a geometric argument.

## Direction counts

Let $L$ count six times the pure exact triples in $I$. Let $u$ count six times those with all three pivots available and $v$ count the missing directions, two per unavailable pivot. Let $M_2$ count twice the unordered pairs of available pivots on these triples. A pure recognition at any other cubic in this system has all three pivots in original interiors there. No such column can also be assigned on $C$. Let $Y$ count six times those foreign recognitions. The contributions before $Y$ are

| available pivots | $L$ | $u$ | $M_2$ | $v$ |
|---:|---:|---:|---:|---:|
| 0 | 6 | 0 | 0 | 6 |
| 1 | 6 | 0 | 0 | 4 |
| 2 | 6 | 0 | 2 | 2 |
| 3 | 6 | 6 | 6 | 0 |

Consequently
$$L+2Y\le u+3v,\qquad L+Y\le M_2+2v.$$
The first estimate eliminates the $8b$ term in [the earlier payment](chain-caps.md#pay-for-the-missing-smooth-pairs-directly). This changes the set of triples used in $u$. In particular one must also change the class bounds.

## Labels and padding

At each triple counted by $u$ all three steps agree up to sign. Read the cosets, maximal runs, sums and entries from the actual common column as in [the labels](labels.md) and [the ranks](ranked.md). Each participating pivot has both first rows, distinct from its central partners. Thus the pivot lies inside its own run and a partner in the same run cannot be at distance one. At consecutive columns, partners cannot pass the pivot or exchange places. These facts hold up to the ends. The same entries can be used on [joined chains](chains.md), since a join identifies the entries at the common column. Choosing only one occurrence per pivot prevents any double count at a shared end. Original paths and chains can be used in separate inequalities.

For all models other than a pair of complete orbits, use $2u\le j^2+3$ on $j$ paths or chains by the three labelled sets. Every endpoint row has weight six. We embed the models in the ordinary rank tables as follows. The translations of entries in each set are fixed within a class, so restricting a valid allocation gives the same entry limits.

1. For incomplete orbits concatenate their participating runs. With increasing ranks $1\le i<j'<l\le a-2$ the gaps are at least two. Use $(i,j'+2,l+4)$ at size $a+4$. The literal sum increases by six.
2. When the repeated coset is complete, change its order from $N$ to $N+4$ and the distance $d$ from $[2,N-2]$ to $d+2$. The other run length is unchanged. The two labels $i+d,i+N-d$ both increase by two. Parity is preserved.
3. For a complete coset and two partners from the same incomplete run, increase the larger rank by two, the sum by two and the run length by two. The cost in the ordinary size bound $2l+1$ is four. With separate runs the old labels require no change. These repeated-run bounds also apply if the first orbit is incomplete and there is a separate upper bound on the entire repeated population $q$. Use its actual partners, rank sums and a formal complete orbit of order at least one more than the longer run, giving size at most $2q+1$ before adding four.
4. In a single complete orbit add two to each of the three cyclic gaps, increasing the order by six. The three differences of gaps and the required residue are unchanged. The original order is at most 109 in our range by the [zero-hole test](orchard_contact_budget.lean).
5. With a complete pair $P,Q,Q$ use the [cyclic boundary estimate](tangent.md#two-complete-cosets) at distance **one**. Single users of $Q$ still have the exterior-point two-colouring. Every used $Q$ pair has distance at least two. In the reflection equation at $P$ the excluded offsets are $-1,0,1$. For $r$ users in $P$ the bound on ordered $Q$ pairs is $r(N-3)$ for odd $N$ and $\min(r(N-2),r(N-4)+N)$ otherwise. Take also the minimum with $r(s+w)$ for $s$ distinct and $w$ repeated users in $Q$. The number of directions is at most three times the resulting ordered number. We retain $3u\le2j^2$.

The [local check](check_contact.py) uses two independent counts of the excluded offsets and cyclic boundaries. The incomplete and single-orbit rows use the two existing allocation verifiers on the indicated larger domains. Padding takes place in the integer models only.

## One active complete pair

Call a class active if it contributes a whole triple to $u$ in at least one system. An ordinary recognition on $C$ is included in this test. Suppose there is an active pair of complete orbits $P,Q$ of order $N$. By [projection from the oval](../../docs/descent/oval-review.md) the real cubic has two components. The odd component contains $P$, the oval contains $Q$, and the step is $\pm1/N$ in circle coordinates. Every step in any active class preserves the components by [the odd pivot argument](joint.md#a-pair-of-full-orbits-restricts-the-other-classes).

Choose a contributing triple and its path at a pivot $q$ on the oval. Projection from $q$ is a homeomorphism on each component, using the tangent at $q$. In particular the direction of $q$ itself is occupied because the paired point belongs to $P$. Six consecutive columns give six successive grid points on **each** component. No open gap between them contains a smooth original. Such a point would give a vertex strictly inside a pencil edge. This gives five empty open gaps of length $1/N$ on each component. The four middle points of each run have both adjoining gaps empty.

Consider any other active class using both components and an oval pivot in its triple. The odd partners on its path are consecutive in the actual pencil. All $N$ old grid points on the odd component are occupied directions at this pivot, even if one of them represents a tangent. Therefore the travelled open arc between consecutive odd partners has length at most $1/N$. Its length is the unsigned step in the circle, because $N\ge12$.

* Any complete grid on either component has order at most $N$ by one of the empty gaps. A second active complete pair must thus have order exactly $N$. A shifted grid of the same order puts a point strictly inside each of the five empty gaps, so both grids must coincide with the old ones. The step and orbit multiset now agree. This proves uniqueness across both cut systems.
* For another class with step strictly smaller than $1/N$, the eight middle points have neither step neighbor among the originals. No participating run or complete orbit can use them. Each run containing a pivot has both first rows and the other partners belong to runs of length at least six. Thus at most $m-8$ positions are used.
* At equality the step lies in the old subgroup. Each orbit meeting the grids is complete there. An active class other than the pair uses at most one of the two grids by [the three-coset obstruction](labels.md#why-three-distinct-cosets-cannot-have-two-complete-ones-here). A class confined to the odd component already avoids all of $Q$. In either case the size is at most $m-N$.

Combining with the count of nonconsecutive positions of the two grids in [the earlier argument](joint.md#a-pair-of-full-orbits-restricts-the-other-classes), every class other than the unique pair uses at most
$$\max\{m-N,\min(m-8,2(m-2N)+3)\}.$$
The argument uses the original six columns, even for an assignment at the end of a chain.

If $m=2N$ with $N\ge55$, write $P,Q$ also for the two elements of the quotient. We have $P+2Q=\kappa$. Neither $2P+Q$ nor $3Q$ can equal this value. If $3P=\kappa$, the union is a closed coset since $P-Q$ then has order two. Its size is at least 110, excluded by zero-hole reinsertion. Otherwise all pure exact triples use one $P$ and two $Q$ points. Thus $L\le 3N(N-1)$.
