# The far edge and the conditional threshold 210

The [entry theorem](orchard_210.lean) adds $210,211,212$ to [the three previous sizes](threshold-213.md). Write $\delta=2[3\mid n]$ and $Q=n-\delta$. All orders and coincidences used in the [local argument](far-edge.md), the derivation of the input from a real counterexample, and the construction of the lower witness are still geometric obligations. See the [audit](geometry-audit.md).

The new price and demand are
$$
 J_2=164Q-1202,\qquad
 H_p=n^2-5n+1-(19n/2-71)p+(4+19p/2)\delta.
$$
Here $J_2$ bounds the sum of the two cover prices. The demand is on the mean at price $p$.

## Up to 156 smooth points

Use the [joint payment](joint.md) on $120\le A\le131$ with at most 42 exterior smooth points on a second curve, and put $k=n-A$. Use $H_{18}=n^2-176n+1279+175\delta$. Through $A=125$, $85\le k\le92$. For the sum $e$ of secondary excesses and the shared pure-direction count $T$, keep
$$
 21e\le10T+\max(10248,500k-34000).
$$
The [incidence check](orchard_joint.lean) uses $85\le k\le104$ and $0\le t_0\le16$ including earlier sizes. For $126\le A\le131$ use instead the second price comparison with $P=4J_2+Q-4-8Ak-9k(A-k+1)$. Both comparisons use price 38 on an individual class.

The [class calculation](check_price_38.py) needs a small change. It is safe to pad the incomplete models to 130 positions. With $A\le129$ a pair of complete orbits has order at most **64**. The two assignments of the integer flow give maximum excesses 4250 on one complete orbit, 4224 for a complete pair and 4446 on the remaining models. Use 4450 up to 129. The order 65 control gives 4466 and needs 130 points. For 130 and 131 retain 4470 and 4580. The bound on a single full orbit uses the [closed-coset test](ranked.md#where-the-two-restrictions-enter), whose least zero-hole margin on $120\le u\le185$ is 1233 at $(n,u)=(212,120)$.

The [payment with cross pairs](threshold-213.md#restoring-the-cross-pairs) rules out $132\le A\le156$. The [direct checker](check_mesh_range.py) gives least margins $142/153$ at $(212,127)$ for the joint comparison and $205315/3657$ at $(211,156)$ for the latter payment. The [independent partitions](audit_chain_range.py) have least slack $76/21$ at $(211,125)$.

For the other cases take first removal size 76, $k\le136$, $\Phi\le54$ and $9n<76^2$. If the exterior residual argument is needed below 90, its only requirements on the removed size are $A>9$, the line and second-curve bounds, and these bounds on $k,\Phi$. The [rough conic test](components282.md#a-conic-cap-independent-of-the-older-prices) gives at most 108 points by $a(a-1)\le a(n-a)+2n$. In the eight-unit comparison the concave quadratic at $n=210$ has values 123 and 564 at 87 and 108. Thus at most 86 points are on a conic. The two rich-line deductions needed for the [residual argument](chains.md#a-residual-payment-on-the-largest-curve) are checked in [the far-edge calculation](far-edge.md#numerical-consequences).

At reference 211 transfer $40(211-4)-105=8175$. The [eleven new boxes](bands_scale.csv) have 17 rows. On these three sizes the [per-size report](every-scale-n.csv) covers 31,332 numerical cases, 29,052 reserve checks and 1,077 positive quadratics. The least positive demand is $5107/100$.

## At least 157 smooth points

Write $m=n-k$. Keep the entirely smooth argument. The [uniform proof](uniform.md) now starts at $m=161$. For $k\ge4$ and $m\ge157$ this pays 98 cases. Use the budget $\lceil(658Q-4816)/9\rceil$ through $k=54$ and $2(657Q-4812)-k(m-k+1)$ thereafter in [the elimination](orchard_augment.lean). One case fails the price, leaving 54 cases.

Write $D$ for the upper bound on ordered failures and $g$ for the bound on internal nontriples. Use $M=\min(117-k,\lfloor(m-9)/2\rfloor)$ in the [two rectangles](threshold-237.md#removing-just-the-diagonals-that-occur). With $M<x<m-8$ and $y=m-x$, the tests $xy\le D$ and $(x-2k-2)y\le g$ leave 206 intermediate losses, all with $157\le m\le165$, $46\le k\le54$, $97\le x\le111$ and $46\le y\le66$. Use
$$
 h=97,\qquad h_0=\max(130,2m-2h+3,m-\lceil y/2\rceil).
$$
Here $130\le h_0\le139$, $g\le416$, and $D<96(m-96)$. A step on more than $h_0$ positions cannot cross the gap between losses at most $m-h$ and losses at least $h$. In the [folded comparison](threshold-222.md#a-dominant-smooth-cubic) the population $s$ outside the participating orbits satisfies $s\le190-m$ and $2s<y$.

* With two distinct orbits $P,Q,Q$ and $q\le m-h$ use at most $2q+1\le h_0$ positions. For $q>m-h$, matching rows gives $p<q$. Put $d=q-p$. Four times $97p+d^2+s(q-s)$ is
$$
194m+2s(m-97-3s+39)-78s+2sd+2d+(2d-49)^2-2401.
$$
It is at least $4\cdot96(m-96)$ by $s\le190-m$ and the displayed size interval. This contradicts the loss bound.
* For three distinct orbits retain the 1764-triple split and $B=117$. When there are more triples the two smaller populations have sum $v\ge89$. The middle one is at least 45, and $97(m-s)>2D$. A low difference therefore exists. As before, a self-pair sent outside the three orbits would cost at least $45(2\cdot118-225)>446$ if the sum of the two larger populations exceeded 117. Use the same [folded width](orchard_fold.lean) with $h=97$ and $R_3=1095$.

The [population audit](audit_fold.py) covers 21,975 two-orbit counts, 389,138 three-orbit counts and 14,901 folded bounds on this subinterval. Use $R=\max(R_3,r(h_0))$ and $c=4J_2-8mk$ in [the two costs](threshold-225.md#large-smooth-sets). The independent calculation over path counts gives least slack $1409/6$ at $(211,51,105,241)$.

For [reinsertion](threshold-237.md#reinsertion) there are at most six outliers. The [separate computation](audit_augment.py) visits 9,009 translations and 48,904 outlier and hole counts. Of these 32,411 survive the energy comparison. The least direct margin is 3006 at $(211,54,2,76)$ and the least endpoint margin is 853 at $(211,54,6,79)$.

## Reproduction

From the research directory run

```sh
python -B triples/verify_210.py
```

This restricted verifier checks the far-edge prices in two ways, redoes the allowance at 38, compares the scale table with its Lean encoding, and recomputes the three new sizes without modifying the saved report. The continuity check reads the earlier reports. It does not rerun their proofs or the previous profile allocations. For a separate proof from source use [the Lean verifier](verify_lean.sh) with Lean 4.36.0.
