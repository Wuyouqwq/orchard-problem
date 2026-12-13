# Contacts on a cubic and the conditional threshold 204

The [entry theorem](orchard_204.lean) covers $n=204,205,206$ and delegates $n\ge207$ to [the preceding argument](threshold-207.md). The conclusion on the real plane still requires the [geometric reduction](geometry-audit.md) and the lower construction. Lean checks implications between the stated inputs, including the arithmetic of the new size block. The allocations on integer labels and the passage from real points to the inputs are separate obligations.

The main change is to [compare two inward rays](contacts.md) on a fixed integral cubic. This permits assignments all the way to the ends. We keep the original interior assignments in the global six-direction count. A second change exploits the integrality of the number of curves through a point.

## Accounts shared by the two systems

Assume a violation. Put $\delta=2[3\mid n]$, $Q=n-\delta$, $E=2(Q-4)$. The unordered pairs off exact triples form the [defect graph](defect.md). Write $D=Q-4-e\ge0$ where $e$ is its number of edges. Retain the [cover prices](far-edge.md#numerical-consequences) and [ordinary transfers](threshold-207.md#ordinary-transfers). For the two actual bills $J_i$ and the demand at price 18 we have
$$
 J_1+J_2\le J_* -164D,\qquad J_*=164Q-1202,\qquad
 H=n^2-174n+1268+173\delta .
$$
Here the saving $164D$ follows by retaining the actual number of defect pairs in the Euler payment, with mean coefficient $8R+2F=82$. In applications where the saving is discarded the previous prices still suffice.

Take an integral cubic $C$ with $m$ smooth originals $I$ and set $k=n-m$. A singular original counts as exterior. Use the following notation.

* Write $g$ and $g'$ for twice the numbers of internal and exterior defect edges, $R=g+g'$ and $z$ for the number across the cut. Then $R+2z=E-2D$.
* $L$ and $O$ are six times the numbers of pure internal and pure exterior exact triples. If $t$ counts triples with one internal and two exterior members, then $2t+O+g'=k(k-1)$. By the [cross-pair identity](threshold-213.md#restoring-the-cross-pairs),
$$
 U=k(m-k+1),\quad S=mk-2t+g=U+R+O,\qquad
 L=m(m-1)+z-S=K-W ,
$$
$$
 K=n^2-3mk-4-\delta,\qquad W=3R/2+O+D .
$$
The failure count $d$ on the ordered completion table is at most $m+S-z=m+U-E/2+W$, and at most $m+mk+E$.
* In a given system let $b$ count original paths on $C$ of length at least six. Use $v$ for missing directions, $u$ for whole contacts and $Y$ for foreign recognitions as in [the contact count](contacts.md#direction-counts). Thus $L+2Y\le u+3v$ and $v\ge Y$. Write
$$
 P_i=8J_i+656D+Q-4-8mk-9U,\qquad
 P=4J_*+Q-4-8mk-9U .
$$
Then $P_1+P_2\le2P$. The [two pivot prices](threshold-258.md#different-numbers-of-positions-at-the-two-types-of-pivot) charge $9/10$ for every missing direction. A direction of $Y$ is missing and uses one of the eight slots of a path on another integral cubic. As in [the joint price](joint.md#a-simultaneous-bound-on-the-number-of-chains) raise its price to $9/8$. This gives
$$
 72b+\tfrac{36}{5}v+\tfrac95 Y \le 8J_i-8mk-9S+g+z.
$$
Substitute $S$ and $g+z\le R/2+Q-4-D$ to get
$$
 720b+72v+18Y+90O+85R+6570D\le10P_i. \tag{1}
$$

For a single complete orbit used alone the order is at most 109. Such an orbit with a contributing triple is closed under completion, and the [reinsertion](threshold-237.md#reinsertion) margin $a(n-a)-(n-a)^2-9a-3(n-a)+13$ is positive for $110\le a\le185$. The least value is 79 at $(206,110)$. We use this only where the available size is at most 185.

## Up to 75 smooth originals

Use all integral cubics with at least 42 smooth originals, including rows of zero charge. Suppose all their sizes $a_i$ are at most 75. Let $j$ be their number and $B=\sum a_i$. For integer $r$ sum $(d_p-r)(d_p-r-1)\ge0$ over points, where $d_p$ is their incidence multiplicity. Two distinct rows meet in at most nine points. The [column proof](orchard_occupancy.lean) gives
$$
 2rB\le nr(r+1)+9j(j-1).
$$
At price 18 every [mesh profile](curves_mesh.csv) has excess at most $69(a_i-42)+24$. For $0\le j\le10$, using $r=1,2$ and $B\le75j$ gives $69(B-42j)+24j<7623\le H$. A direct calculation with the unrelaxed mesh profiles and least collisions has maximum 6972. This proves $j\ge11$.

The [fixed point](orchard_weights.lean) satisfies
$$ t=9\sum_i\frac{(a_i-t)_+}{a_i-9}.$$
If $t<31$, each summand is at least $1/3$ and $t\ge33$, impossible. We can therefore start the unremoved scalar comparison at 31. Its first price is 18 up to 39.979 and its second price is 20.52 through 43.059, covering $\sqrt{9\cdot206}$. This removes the obstruction to the old comparison at $(m,x)=(72,63\ldots66),(73,63\ldots65),(74,65)$ without excluding any configurations by assumption.

## The other small curves

Write $m$ for a largest smooth size and $x$ for the larger of 33 and the maximum number of smooth originals outside $I$ on a second integral cubic. Use [the residual argument](chains.md#a-residual-payment-on-the-largest-curve) from $m=76$ through 127, except when $m\ge109$ and $x\le42$. Here $k\le130$, $\Phi\le54$ and $9n<76^2$. The rough conic test gives at most 105. In the [eight-unit bound](components282.md#a-conic-cap-independent-of-the-older-prices) the concave quadratic at 204 has values 123 and 501 at 87 and 105. Thus a conic has at most 86 originals. Retain the rich-line deductions of the [far-edge calculation](far-edge.md#numerical-consequences).

The reference is 205 with gain $42(205-4)-108=8334$. Use the [25 boxes](bands_tile.csv) with 35 rows, including the unremoved box. The [tile checks](orchard_tile.lean) use the same profiles as the earlier sizes. In the [three reports](every-tile-n.csv) there are 20,196 cases including the delegated direct tests, 22,938 reserve comparisons and 2,307 positive quadratics. The least demand is $22563/100$.

## The secondary curves when $x\le42$

Take $109\le m\le127$. In each system use $T=Y+O$, with $Y$ counting pure internal recognitions on other contributing curves. The secondary excess $e'$ satisfies
$$
 7e'\le12T,\qquad 21e'\le10T+B_0,\qquad B_0=\max(10248,500k-34000).
$$
These are the [secondary estimates](joint.md#how-much-can-the-other-curves-contribute) with the column comparison checked now for $77\le k\le97$. Either all foreign recognitions or only the positive secondary curves can be used consistently in the accounts.

For $109\le m\le119$ keep the ordinary recognition count. Use [the distinguished class comparison](threshold-207.md#a-distinguished-class) at price 38, rate 61, allowance 3170 and secondary pair rate 40. The [allocations](check_contact.py) check the incomplete model of size 119, all single orbits through 109 and pairs through order 59. At most one complete pair is active by [the empty gaps](contacts.md#one-active-complete-pair). Write $w$ for the adjusted count and $j$ for the number of chains on $C$. Use
$$
 D_*=\lfloor(21H-10K-B_0-1)/11\rfloor,\qquad J=\lfloor(K-D_*-1)/42\rfloor.
$$
Through $J$ chains the class comparison gives $w\le38j+D_*$. Above $J$ the same follows from $w+4j+T\le K$. Consequently $21(w-18j+e')\le11D_*+10K+B_0<21H$, also with a vanishing primary contribution. The [proof](orchard_contact_joint.lean) sums over the two systems.

## Two statistics at 120 through 127

Use one geometric case for both systems. Let $j$ count [chains](chains.md) on $C$. Start with all chains before dropping nonpositive classes. The original excess is covered after allowing six directions per failed join. If the remaining primary excess is positive put $w=w_0-6f$, where $w_0$ counts ordinary recognitions in directions and $f$ is the number of failed joins. The contribution to the demand from this side is at most $X=w-18j+e'$. Let $u$ count the whole contacts on the same chains. A triple recognised in an original interior is available with the same choice at that pivot. A shared end gives the same labels after a join. Keep even the classes with $w_0=0$ if they contribute to $u$. A class contributing to neither statistic may be removed, decreasing $j$ and increasing $X$.

Set $S_0=3R/2+D$ and $F=\max(0,K-T-S_0-u)$. We have
$$
 w+4j+T+S_0\le K\le u+F+T+S_0,\qquad
 72j+9T+\tfrac{17}3 S_0+\tfrac{12}5F\le P_i . \tag{2}
$$
Indeed two directions are reserved at each distinct chain end, giving $w_0+4j\le L-Y+2f$. An end cannot be recognised on a foreign curve. For the price use $j\le b$ and $0\le F\le3(v-Y)$ in (1). In particular $0\le T\le K$. If the primary contribution is nonpositive use $X=e'$ and keep only $9T\le P_i$ and $0\le T\le K$ from this comparison.

Here are the five cases. For the last case let $\Delta=K-3N(N-1)$ and otherwise put $\Delta=0$. Then $\Delta\le S_0+T$ by the [complete-pair bound](contacts.md#one-active-complete-pair).

| key | Active complete pair | Classes outside the pair |
|---:|---|---|
| 0 | None | Incomplete sizes $m,m+4$, single limits $109,115$ |
| 1 | $N\le39$ | Incomplete sizes $\max(116,m-8),\max(116,m-4)$, single limit 45 |
| 2 | $40\le N\le55$ | At most 97 positions, rate 51 |
| 3 | $56\le N$, $2N<m$ | At most 71 positions, rate 38 |
| 4 | $2N=m$ | Same rate 38 |

The two sizes refer to $w_0,u$ respectively, after [padding](contacts.md#labels-and-padding). In case 1 either statistic on the pair is bounded by 41 times its chains. The other classes have at most $m-8$ positions and any complete single orbit has order at most $N$. In cases 2 through 4 use the size bound $\max(m-N,\min(m-8,2(m-2N)+3))$ for the remaining classes. This gives the displayed sizes and the single limits 61 or 69 after padding. A pair present in only one system contributes zero on the other side and can be assigned zero chains there.

For each $m$ and case the [dual table](contact_dual.csv) provides a common $\lambda$ for both systems. The [weighted comparison](orchard_contact_charge.lean) has multipliers $a,b',c,h$, scaled along with $\lambda$ by 100000 in the file. All are nonnegative, with
$$
 a,c\le1,\quad b'\le12\lambda/5,\quad b'+h\le a+17\lambda/3,\qquad
 (36-26c)/21\le a+9\lambda-b'-h.
$$
The comparison allowing $w_0$ in place of $w$ is
$$
 (1-a)w_0+b'u-(18+4a+72\lambda)j
 < H-\lambda P-(a-b')K+h\Delta-c B_0/21. \tag{3}
$$
To see why it works, weight the two secondary bounds by $1-c,c$, use (2) with prices $a,b',\lambda$ and use $\Delta\le S_0+T$ with price $h$. The remaining coefficients of $S_0,T,F$ have the required sign. This gives $X-H+\lambda(P-P_i)<0$. When the primary contribution vanishes, maximize $B_0/21+(10/21-9\lambda)T$ on $[0,K]$ separately. Summing the strict inequalities contradicts the demand on the mean since $P_1+P_2\le2P$.

For (3) use [the class bounds](contact_caps.csv), each a minimum of lines $pi+I$ on $i$ chains. The [flow checker](check_contact_caps.py) checks both orientations. For keys 0 and 1 put $c_0=0,41$ respectively. Each statistic satisfies $2w_0,2u\le\max(i^2+3,2c_0 i)$ in one contributing class, with $i\ge3$. The bound persists under addition of two such classes. When every class has at most $j/2$ chains this gives $4w_0,4u\le j\max(j+2,4c_0)$. Otherwise keep one largest class with $i\ge j/2$ and use the combined bound for $j-i$. In keys 2 through 4 apply the class lines to the unique complete pair and both the rate and quadratic to the remaining classes. The [shape](orchard_contact_shape.lean) and [interval proofs](orchard_contact_rows.lean) check two ranges of $j$ and a final price $a=1,b'=h=0$ where the left side decreases. The [independent audit](audit_204.py) adds the weighted values over arbitrary partitions of the chain count. The smallest independent margin from 109 through 127 is $43/3$ at $(205,119)$.

## The support bound from 128

The [smooth branch](orchard_branches.lean) treats a configuration with no exterior point and the [uniform cases](uniform.md) $m\ge161$, $64(k+4)\le15(m-4)$, in particular every $m\ge174$ with an exterior point. In the remaining range use the cheaper system, so $P_i\le P$. From here on we use **original paths**, including both their ends. For $t\le W$ define
$$
 C(t)=\min(3P-17t,3P-27t+15E).
$$
By (1), $R\le E$ and the contact inequality,
$$
 2160b+216v+170(W-t)\le10 C(t),\qquad K\le W+u+3v .
$$
In particular $b\le B=\lfloor C(t)/216\rfloor$ and $36(u-30b)\ge36(K-t)-5C(t)$.

For $128\le m\le152$ take $t=0$ unless $m=128$ and a complete pair of order 64 is active. In this case $L\le12096$ so $W\ge330$ and take $t=330$. For $153\le m\le170$ put
$$
 d_0=(h-1)(m-h+1)-1,\qquad
 h=96\ \text{through 165},\quad 94\ \text{through 169},\quad 92\ \text{at 170}.
$$
Test $W\ge t$ with $t=d_0+1-m-U+E/2$.

Write $N_0=\lfloor m/2\rfloor$. Use $I=3N_0(N_0-33)+270$ for the individual allowance at price 30. Replace 270 by 240 at $m=128$ when the order-64 pair is absent. The [contact prices](check_contact.py) give this allowance on the padded incomplete models, on complete single orbits through 115 and on complete pairs. Rates below are in **fifteenths** of a direction per path and $r(a)=\lceil(414a-3675)/50\rceil$ as in [the ranked comparison](ranked.md).

| situation | rate on the pair | rate on all other classes |
|---|---:|---:|
| no pair | — | $r(m+4)$ |
| order through 55 | 885 | $r(\max(130,m-4))$ |
| order above 55 | $\lfloor(33N_0-39)/2\rfloor$ | 900 through $m=163$, then 960 |
| 128 with order through 42 | 675 | $r(130)$ |
| 128 with order 43 through 63 | 1013 | 765 |

The last two rows replace the pair rows at 128 when the order-64 pair is absent. For orders above 55 the other classes use at most 107 or 119 positions respectively and complete single orders at most 85 before padding. For orders 43 through 63 at 128 the corresponding bounds are 87 and 63. Use the single limit from reinsertion whenever the class does not have a stronger limit.

The [path proof](orchard_contact_classes.lean) and [three block checks](orchard_contact_budget.lean) verify
$$
 u-30b\le D_*=\left\lfloor (36(K-t)-5 C(t)-1)/36\right\rfloor .
$$
For clarity, discard nonpositive excesses. A remaining pair needs at least 46 paths by $3u\le2i^2$, another class at least 60 by $2u\le i^2+3$. A single contribution fits by $I\le D_*$. Otherwise keep the pair if present or one arbitrary class, and combine the remaining nonpairs at their common rate and quadratic. Test all splits into the two sizes at total $B$, using monotonicity of excess on the positive range. The independent check allows arbitrary numbers and sizes of nonpairs. Its minimum slack is $187/12$ at $(205,128)$ without an order-64 pair.

This contradicts $W\ge t$. Thus $m\ge153$ and up through 170,
$$
 d\le d_0,\qquad g\le\min(E,\lfloor (2(d_0-m-U)+E)/3\rfloor).
$$
Above 170 use $d_0=m+mk+E$, $g\le E$.

## Intermediate translations and reinsertion

Let $M=\min(114-k,\lfloor(m-9)/2\rfloor)$, and use the [off-diagonal tests](threshold-237.md#removing-just-the-diagonals-that-occur). A translation of loss $M<x<m-8$ and overlap $y=m-x$ has
$$
 xy\le d_0,\quad (x-2k-2)y\le g,\quad (x-2)y\le S-z .
$$
The first two tests leave 241 choices with $153\le m\le162$, $96\le x$, $42\le y\le66$, $d_0<95(m-95)$ and $m-\lceil y/2\rceil\le133$.

If a complete pair of order $N\ge56$ is active, then $N\le y$ or $y\le2(m-2N)$ according as a grid maps to a grid or every surviving pair needs an outsider. Thus $N\le66$. The other classes use at most 107 positions, so $u\le60b+1900$ by the price checks, with actual maximum single-pair allowance 1644.

Otherwise all pairs have rate at most 59. Put $h_0=\max(2m-189,m-\lceil y/2\rceil)\le135$. For nonpairs we use the [folded pencil](folded.md) with the following changes.

* For support through $h_0$ use the rank tables at sizes 133, 134, 135 and 139 according as $h_0\le129$, $h_0=130$, $h_0=131$ or $h_0>131$. They include padding. The price in hundredths is $r_0=6875,6895,7100,7300$, respectively. The 134 test uses the separately checked price 68.95.
* A step on more than $h_0$ positions loses at most $m-h_0+2<192-m$. The gap between losses at most $m-96$ and at least 96 means every multiple is low. The number $s$ outside participating orbits satisfies $s\le188-m$, $2s<y$. The given translation gives a high difference between participating orbits, excluding one orbit. With two populations $p,q$ and repeated $q\le m-96$ use the repeated-run model on at most $2q+1$ positions before padding. Otherwise match rows to get $p<q$. Now $96p+(q-p)^2+s(q-s)\ge95(m-95)$ by the [square comparison](orchard_contact_width.lean). This contradicts the bound on failures.
* With three populations $a\ge b'\ge c$ and at most 1551 whole triples on $i$ paths, use $2u_i\le i^2+3$ through $i=135$ and $u_i\le9306$ thereafter, giving price 68.75. With more triples, $v'=b'+c\ge83$, $b'\ge42$, $s\le c$ and $96(m-s)>2d_0$, so there is a low difference. There is also a high difference. The self-pair argument gives $b'\max(0,2(a+b')-207)\le404$, forcing $v'\le a+b'\le108$. Averaging on a coset of the step group gives $96N\le2(ab'+sc)$ for its order $N$.

In the last case at an odd-component pivot there are at most three adjacent slots of the prescribed unsigned difference on the folded theoretical grid. Each other successive gap of the path costs a missing direction. Including both endpoints gives width $N-b'+4$, bounded by
$$
 G=\max\left(1,4+\left\lfloor
 \frac{16mv'-768v'-16v'^2+(336-2m)^2}{1536}
 \right\rfloor\right).
$$
By [the same two estimates on the other path families](folded.md#the-width-in-the-pencil),
$(v'-4+4G)u_i\le6G(v'-4)i$. Use $r_1=6875$ through 157, 6895 at 158, 7100 through 160 and 7300 above. The [width proof](orchard_contact_width.lean) gives $100u_i\le r_1 i$. The independent calculation uses 14,020 folded comparisons on the three populations separately.

For $r=\max(r_0,r_1)$ we now have $100u\le rb$ or $u\le60b+1900$. The [translation test](orchard_contact_turn.lean) uses
$$
 t=\max(0,(x-2)y+E/2-U,\lceil3(x-2k-2)y/2\rceil)\le W
$$
and checks $rC(t)<21600(K-t)$ and $6000C(t)<21600(K-t-1900)$. Both contradict the account at $t$, since $r\ge3000$. Optimizing the residual payment and the integer path count gives minimum independent slack $51/2$ at $(n,m,x,b)=(205,158,102,278)$.

The [retained coset proof](threshold-237.md#reinsertion) gives at most six outliers since $7(m-8-\lfloor d_0/m\rfloor-k-1)>g$, with minimum slack 38. Use $d_0-2s(m-2s)$ on the retained set with $s$ outliers. The energy bound and concavity give positive reinsertion margin. The independent audit visits 43,921 hole counts with minimum margin 647 at $(n,m,s,r)=(204,153,6,79)$.

## Local verification

Run from the research directory

~~~sh
python -B triples/verify_204.py
~~~

Use the option `--skip-flows` after a separate run of [the contact prices](check_contact.py) and [the two-statistic prices](check_contact_caps.py). The [main Lean script](verify_lean.sh) lists the imports in dependency order. The three-size check uses previously verified tables. It does not rerun the preceding intervals.
