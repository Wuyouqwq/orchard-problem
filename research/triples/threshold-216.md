# Opposite sectors and a single shared payment at 216

The [entry theorem](orchard_216.lean) adds $216\le n\le218$ to
[219](threshold-219.md). With $\delta=2[3\mid n]$ and $Q=n-\delta$
the [new prices](relays.md) give
$$
 \overline J_9\le84Q-621-309t_4-66X,\qquad
 H_p=n^2-9n+50-(19n/2-71)p+(8+19p/2)\delta .
$$
A triple paid in two transverse singletons needs just one of
the payments. At opposite failed sectors distinguish two
double requests from two different apices and use the actual
partners of the single requests. In the cover take the extra
credit on an interior rejection only when the two senders each
have three G letters. The [review guide](geometry-audit.md)
lists the remaining real-geometry obligations.

## Smooth size at least 161

Keep $W$, the [two pivot prices](threshold-258.md#different-numbers-of-positions-at-the-two-types-of-pivot)
and the small and uniform branches of [222](threshold-222.md).
Let $m=n-k$, $U=k(m-k+1)$. Use $\lceil(674Q-4976)/9\rceil$
through $k=54$ and $2(673Q-4972)-U$ thereafter. For $k\ge4$
there are 30 uniform cases and three further price exclusions.
The remaining 126 have $13\le k\le56$. Use
$M=\min(121-k,\lfloor(m-9)/2\rfloor)$.

For $M<x<m-8$ write $y=m-x$. The [two rectangles](threshold-237.md#removing-just-the-diagonals-that-occur)
leave 197 losses with $161\le m\le170$, $101\le x\le114$ and
$47\le y\le68$. The [gap proof](orchard_peak.lean) still uses
$h=100$ through 167 and 101 thereafter. The number
$h_0=\max(2m-2h+3,m-\lceil y/2\rceil)$ lies between 131 and 141.
For a class using more than $h_0$ positions there are at most
31 outsiders. Thus the same bound $s\le34$ on this population
applies at the smaller sizes.

The [folded estimate](orchard_fold.lean) retains the three-orbit
upper limit 117. In the crossed two-orbit comparison of
[222](threshold-222.md#a-dominant-smooth-cubic) use
$2s(m-100-3s+41)-82s$ in place of $2s(m-100-3s)$.
The parenthesis is nonnegative even at $m=161$ and $s=34$.
Use the same $s\le200-m$ in bounding the negative term.
The extended [population audit](audit_fold.py) checks 40,270
pairs, 760,785 triples, 28,974 folded bounds and 304 grids.

Use $J_2=168Q-1242$ and $c=4J_2-8mk$. The minimum margin over
path counts is $2074/3$ at $(n,k,x,b)=(217,53,108,248)$.
In the [reinsertion argument](threshold-237.md#reinsertion)
there are still at most six outliers. The [integer audit](audit_augment.py)
tests 23,120 translations and 139,815 outlier and hole counts.
Of these 68,306 survive the energy test. The minimum direct and
endpoint margins are both 617 at $(n,k)=(216,13)$.

## Remaining sizes

Use [the shared budget](threshold-225.md#one-distinguished-class)
with $J_2$ above. This excludes $135\le A\le160$ with minimum
deficit $637/627$ at $(217,135)$. When $x\le42$ on the second
curve use the [joint bound](joint.md) with
$H=H_{18}=n^2-180n+1328+179\delta$. Its first comparison at
38 applies to $120\le A\le126$, giving $90\le n-A\le98$.
The second comparison at 38 applies to $127\le A\le134$.
The [direct check](check_mesh_range.py) gives a minimum joint
margin $14/51$ at $(n,A,J_*)=(217,133,191)$ with allowance
5,505. The [other check](audit_chain_range.py) uses all chain
partitions. No new allocation tables are needed.

For the [remaining comparisons](threshold-258.md#the-remaining-interval-comparisons)
keep removal size 77, $k\le141$, $\Phi\le54$, $9n<77^2$.
At reference 217 transfer $36(217-4)-72=7596$. The
[nine new boxes](bands_scale.csv) have 20 rows. The
[per-size replay](every-scale-n.csv) checks 32,487 cases,
47,595 reserves and 1,437 positive quadratics. The least
positive demand on these three sizes is $10329/50$.
