# A support estimate at price 24 and the conditional threshold 207

The [entry theorem](orchard_207.lean) deals with 207, 208 and 209 and then calls [the earlier result](threshold-210.md). We retain the geometric assumptions in [the audit](geometry-audit.md), including the passage from a real configuration to the two cut systems. All sizes here count **smooth** originals. A singular original counts as exterior.

Write $\delta=2[3\mid n]$, $Q=n-\delta$, $E=2(Q-4)$ and $J_2=164Q-1202$. A counterexample has at most $Q-4$ unordered pairs off exact triples. These pairs form the [defect graph](defect.md). The sum of the two cover bills is at most $J_2$. For a set of $m$ smooth points, put $k=n-m$. Let $g$ count twice the internal defect edges and $z$ count the edges across the cut. Thus $g+2z\le E$. Retaining the split matters in the payment below.

## Ordinary transfers

Use the [far-edge proof](far-edge.md) with its cover unchanged. In the six-direction account set $H=2+p/2$ with $18\le p\le27$. Keep the same $R_0,G,T,U,r$, paid flags and edge savings, and use
$$
 \Delta=3,\quad R=R_0-3,\quad \beta=r+21/2,\quad
 \epsilon=3,\quad t=\beta+\epsilon,\quad Q_0=H-11.
$$
Define $B,\eta,F,c,c_2$ from these prices as before. A **special center** can still use $t$, comprising $\beta$ from its two boundary requests and $\epsilon$ from the specified edge or deficiency. An ordinary center with one failure, no high neighbor and an ordinary neighbor can take
$$
 \tau=1-R+G+T/2-Q_0-F=t-9/4
$$
from an adjacent ordinary center with multiple failures. These are different cases by definition of a special center. The latter transfer uses the [ordinary edge argument](exposed.md#transferred-edges-and-multiple-failures). Each transfer uses the same edge at both endpoints, and its recipient satisfies $1-R+\max(T,G+T/2-Q_0)-\tau\le F$. A sender with $f\ge2$ failures uses $j\tau$ instead of $jt$ in [the ordinary estimates](relays.md#prices-and-ordinary-centers). There is no additional saving on the regular ends of a special face. In particular a simultaneous boundary request and a full opposite corner still use the original far-edge rule.

At $H=11$ these choices give $R=24$, $B=c_2=45/4$, $c=15/4$, $\eta=15/4$, $F=-19/2$ and $\tau=57/4$. At $H=31/2$ they give $R=291/8$, $B=261/16$, $c_2=279/16$, $c=39/8$, $\eta=51/16$, $F=-65/4$ and $\tau=123/8$. The [fraction check](check_far_edge.py) and [direct assignments in sixteenths](audit_far_edge.py) check both endpoints. Every fixed choice gives an affine comparison in $p$. There are 47 ordinary cases and 18,775 simultaneous choices of requests in 3,648 masks per endpoint, as well as 381 slot cases, 255 regular quadrilaterals and eight missing-flank cases. The rich-line allowance $\max_j\min(64j,205-18j)$ is 151. Even allowing another 418 from order 12, the rich-line comparison has slack at least 38.

Thus $8R+2F=19H-36$ and $4(8R+2F)+24R=142H-294$. The lower demand on the mean is
$$
 H_p=n^2-3n-10-(19n/2-71)p+(2+19p/2)\delta,
 \qquad H_{18}=n^2-174n+1268+173\delta.
$$
The gain over the previous prices is $2(Q-4)-3$, equal to 405 at 208.

## A distinguished class

For a class of $j$ paths or chains let $u$ be its recognized directions. Use $3u\le2j^2$ and the [ranked estimates](ranked.md). With no pair of complete orbits we have $2u\le j^2+3$. A complete orbit used alone has order at most 112. Indeed for $113\le u\le185$ the zero-hole reinsertion margin $u(n-u)-(n-u)^2-9u-3(n-u)+13$ is positive, with minimum 340. This is used only where the available size is at most 185.

**At most one class can use a complete pair of order greater than one third of the size.** Apply the [component and projection argument](joint.md#a-pair-of-full-orbits-restricts-the-other-classes) to a largest such pair of order $N$ in $m$ positions. A distinct pair of order $M\le N$ in a different subgroup needs either $M\le N/2$ or $M\le m-2N$. If the subgroup is the same, changing a coset costs at least $N$ more points and keeping both cosets fixes the step up to sign. Here the class is defined by the step and the participating orbit multiset. The position in the other component is fixed by the parity of the triple. This is where the projection argument for real cubics is used.

The [class lemma](orchard_class_price.lean) uses a rate $r/15$, a price $p$ and an allowance $I$ for every class, with a smaller pair rate $c$ away from one distinguished class. Write $b=\sum j$, $M=\sum u$ and
$$
 C(i)=\min(\lfloor 2i^2/3\rfloor,\lfloor ri/15\rfloor),\qquad
 D(i)=\min(C(i),\max(ci,\lfloor(i^2+3)/2\rfloor)).
$$
A class with $u>pj$ needs at least $l=\lfloor3p/2\rfloor+1$ paths. Discard the classes with nonpositive excess. The inequalities for $D$ persist under addition of two remaining classes since their sizes are at least 37. For example when a linear term $ci$ meets a quadratic term, if $c\ge j$ the latter is at most $cj$, and otherwise $ci\le ij$. The excess bounds $C(i)-pi,D(i)-pi$ are nondecreasing for $i\ge l$. For $b\le J$ it therefore suffices to check
$$
 I\le D_*,\qquad
 C(i)+D(J-i)-pJ\le D_* \quad(l\le i\le J-l)
$$
to get $M\le pb+D_*$. When only one class remains its individual allowance suffices. The [independent audit](audit_207.py) uses arbitrary partitions instead of this merging argument.

## Up to 130 smooth originals

For $120\le m\le130$ and at most 42 exterior originals on any second smooth locus, use the [joint payment](joint.md). Set $Z=n^2-3mk-4-\delta$, $U=k(m-k+1)$ and $P=4J_2+Q-4-8mk-9U$. On each side take $p=38$, $c=44$ and

| $m$ | 120–125 | 126–127 | 128 | 129 | 130 |
|---|---:|---:|---:|---:|---:|
| $r$ | 975 | 1003 | 1003 | 1003 | 1003 |
| $I$ | 3890 | 4090 | 4250 | 4340 | 4470 |

The [two flows](check_price_24.py) use the reduced single-orbit cutoff. The last four rates use the 130-place rank table. The maximum physical pair order away from the distinguished class is 43. For $m\le124$, $83\le k\le89$ and the secondary payment gives $21e\le10T+\max(10248,500k-34000)$. The [new comparison](orchard_trade.lean) uses $D_*$ equal to the largest integer strictly below
$$
 \begin{cases}
 (21H_{18}-10Z-\max(10248,500k-34000))/11,& m\le124,\\
 (1071H_{18}-198Z-182P)/873,& m\ge125.
 \end{cases}
$$
Use $J=\lfloor(Z-D_*-1)/42\rfloor$. For more chains the bound $w+4b\le Z$ suffices. The least slack of this test is $32/153$ at $(207,130)$. Using independent partitions and the exact secondary incidence bounds gives least slack $8434/357$ at $(208,126)$.

For the remaining cases remove a largest smooth locus from size 76. We have $k\le133$, $\Phi\le54$ and $9n<76^2$. The rough conic test gives $a\le106$. In the [eight-unit estimate](components282.md#a-conic-cap-independent-of-the-older-prices) at 207 the concave quadratic is 123 at 87 and 541 at 106, so $a\le86$. The 208 reference transfer is $42(208-4)-108=8460$. The [eleven boxes](bands_slice.csv) and [17 rows](orchard_slice_data.lean) are verified by [the slice proof](orchard_slice.lean). The [report](every-slice-n.csv) has 21,348 cases, 26,784 reserve checks and 1,179 positive quadratics. The minimum demand is $7221/10$.

## The support estimate from size 131

If there is no exterior point use the [entirely smooth branch](orchard_branches.lean). Use the [uniform branch](uniform.md) when $m\ge161$ and $64(k+4)\le15(m-4)$, in particular from 174. Otherwise let $J$ be the cheaper actual cover bill, $2J\le J_2$. We use **original paths** on the cubic. Write $b$ for their number, $\nu$ for the number of missing pure internal directions and $M$ for the recognized directions. As in [the two types of pivot](threshold-258.md#different-numbers-of-positions-at-the-two-types-of-pivot) let $S=mk-2t+g$ where $t$ counts triples with one smooth member and two outsiders. Thus
$$
 U+g\le S\le mk+g,\qquad
 m(m-1)+z\le S+M+8b+3\nu,\qquad
 72b+\tfrac{36}5\nu\le4J_2-8mk-9S+g+z .
$$
Here the second inequality retains [all the cross defects](threshold-213.md#restoring-the-cross-pairs). Off-diagonal failures in the completion table are internal defects or are paid by triples with two smooth members and an exterior point. Those triples have $S-g-z$ ordered smooth pairs. The total failure count $d$ thus satisfies $d\le m+S-z$.

For $131\le m\le170$ put $N=\lfloor m/2\rfloor$, $I=3N(N-31)+288$. Take the rank rate at $m$, $p=24$ and $c=57$ since every nondistinguished full pair has order at most 56. In both [directions of the flow](check_price_24.py) there are 16,101 new price-24 comparisons, together with the separate complete-pair checks. The maximum excess above the quadratic part is 276 on pairs and 288 on incomplete models. The single-orbit bound 6852 fits already at 131.

For $m<155$ set $T=U$ and $A=4J_2-8mk-9T$. Write $S=T+w$. Since $g\le w$ and $2z\le E$ we have
$$
 72b+\tfrac{36}5\nu\le A-8w+z,\qquad b\le\lfloor(A+E/2)/72\rfloor .
$$
For $155\le m\le170$ let $h$ be 96 through 165, 94 through 169 and 92 at 170. Set
$$
 d_0=(h-1)(m-h+1)-1,\quad T=d_0+1-m,\quad
 A=4J_2-8mk-9T+\min(E,T-U).
$$
Suppose $S-z\ge T$, and set $w=S-z-T\ge0$. Now $g\le\min(E,T-U)+w+z$, so
$$
 72b+\tfrac{36}5\nu\le A-8w-7z,\qquad b\le\lfloor A/72\rfloor.
$$
With the respective upper limits on $b$, the [support proof](orchard_support.lean) checks the class test with $D_*=I$, as well as
$$
 32A+72I<72(m(m-1)-T).
$$
The least difference divided by 72 is $89/9$ at $(208,170)$. Substituting $M\le24b+I$ into the internal count contradicts this test in both cases. In the first case the $+z$ on the right of the bill is more than paid by $+z$ on the left of the internal count. This excludes $131\le m\le154$ and gives
$$
 d\le m+S-z\le d_0,\qquad g\le\min(E,\lfloor(2(d_0-m-U)+E)/3\rfloor)
$$
up to 170. For $171\le m\le173$ use $d_0=m+mk+E$ and $g\le E$.

## A class at intermediate loss

Take $M_0=\min(117-k,\lfloor(m-9)/2\rfloor)$. As in [the off-diagonal argument](threshold-237.md#removing-just-the-diagonals-that-occur), an intermediate translation has loss $M_0<x<m-8$, overlap $y=m-x$, $xy\le d$, $(x-2k-2)y\le g$ and $(x-2)y\le S-z$. The first two cost tests leave 309 choices, all with
$$
 155\le m\le164,\quad 44\le k\le54,\quad 96\le x\le113,\quad
 42\le y\le68,\quad d<95(m-95).
$$

First suppose there is a pair of full orbits of order $N\ge56$. Every other class without a pair uses at most $\max(m-N,2(m-2N)+3)\le108$ positions by [the component argument](joint.md#a-pair-of-full-orbits-restricts-the-other-classes). A translation either sends a complete orbit onto one of these two orbits, so $y\ge N$, or at most $2(m-2N)$ pairs survive. In the latter case $2N\le m-\lceil y/2\rceil\le137$, so in either case $N\le68$. Other pairs have order at most 55. The [flow and cycle bounds](check_price_24.py) give $M\le59b+1700$ with the maximum single-pair excess 1685.

Otherwise all pairs satisfy $u\le56j$. For the classes without a pair use [the folded pencil](folded.md) with $h=96$ and
$$
 h_0=\max(130,2m-189,m-\lceil y/2\rceil).
$$
We show $u\le73j$ and $u\le38j+I'$ with $I'=5100$ through 161 and $5700$ thereafter. When there are at most $h_0$ positions, use the ranked estimates padded to 134 or 139 respectively. Otherwise the step loses less than $192-m$ and every multiple has low loss. In particular the outside population satisfies $s\le188-m$ and $2s<y$.

* With two orbits $P,Q,Q$, the repeated population $q\le m-96$ uses the padded model on at most $2q+1$ positions. If $q>m-96$ then the matching of rows forces $p<q$. Now $96p+(q-p)^2+s(q-s)\ge95(m-95)$ by completing the square as in [the width proof](orchard_width96.lean), contradicting the failure bound.
* With three orbits $a\ge b'\ge c$ and $t'=u/6\le1764$, use $2u\le j^2+3$ up to $j=145$ and $u\le10584$ from 146. Otherwise $v=b'+c\ge89$, $b'\ge45$ and $96(m-s)>2d$, so there is a low difference. The self-pair argument gives $a+b'\le110$ since $45(222-210)>410\ge g$. On summing over a low coset of translations in a step group of order $N$, we get $96N\le2(ab'+sc)$. Thus
$$
 N-b'+2\le G=\max\left(1,2+\left\lfloor
 (16mv-768v-16v^2+(344-2m)^2)/1536\right\rfloor\right).
$$
As in [the folded calculation](folded.md#averaging-over-one-low-difference), $4t'\le(v-4)^2$, $4t'\le l^2$ and $t'\le G(j-l)$, where $l$ counts the other two path families. Consequently $(v-4+4G)u\le6G(v-4)j$. Combining this with $2u\le3(v-4)^2$ gives both claimed prices. The [direct population audit](audit_207.py) instead keeps the three separate sizes in 9,250 folded bounds.

A class with $u>56j$ needs $j\ge112$. The two prices imply $35(u-56j)\le17I'$. Using the quadratic up to $j=146$ gives $u\le129j-8175$ by $(j-112)(146-j)\ge0$, and the same follows from $u\le73j$ above 146. Thus with at most one such class use $M\le56b+I''$ with $I''=2480$ through 161 and 2770 thereafter. With two or more use $M\le129b-16350$.

## Closing the gap

Put $T=\max((x-2)y,U+\max(0,(x-2k-2)y))$ and $C=4J_2-8mk$. The estimates on $g+2z$, $S-g$ and $S-z$ give
$$
 720b+72\nu+70(S-T)\le
 P=\min(10(C+Q-4)-5U-85T,\ 10(C-7T-U-(x-2)y)).
$$
The [translation proof](orchard_sharp.lean) tests $(p+8)P<720(m(m-1)-T-I)$ for $(p,I)=(56,I''),(129,-16350),(59,1700)$, excluding every intermediate loss. Optimizing the actual $g,z$ costs and partitioning the path budget independently gives least slack $215/2$ at $(n,m,x,b)=(208,157,104,257)$.

The [retained coset argument](threshold-237.md#reinsertion) then gives at most six outliers since $7(m-8-\lfloor d_0/m\rfloor-k-1)>g$ with slack at least 24. The energy estimate with $s$ outliers uses $d_0-2s(m-2s)$ and $M_0$. The minimum reinsertion margin is 241 at $(n,m,s,r)=(208,155,6,81)$, verified separately on all 40,662 hole counts up to the energy bounds.

## Local verification

From the research directory run

```sh
python -B triples/verify_207.py
```

This reads the previously certified profile and rank data, checks the new flows in both directions and verifies the new interval. Use `--skip-flows` after a separate run of [the price checks](check_price_24.py). The [Lean verifier](verify_lean.sh) includes these modules. Its final theorem assumes a geometric reduction and a witness. The allocation computations and the conversion of a real arrangement to the local models are outside that theorem.
