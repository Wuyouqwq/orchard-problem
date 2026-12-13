# The angular calculation at sizes 75 through 79

Use the notation and reduction in [fibres-80.md](fibres-80.md).
A violation at size $n$ cannot have an integral real cubic with the
indicated number $m$ of smooth originals, subject to the same
geometric inputs. This statement holds for any such cubic.

| $n$ | $m$ | Exceptions to $(3R,b)=(104,24)$, written as $m\mapsto(3R,b)$ |
|---|---|---|
| 75 | 61–69 | |
| 76 | 60–69 | $60\mapsto(97,24)$ |
| 77 | 62–69 | $62\mapsto(109,27)$ |
| 78 | 62–69 | |
| 79 | 64–69 | $64\mapsto(109,25)$ |

Keep $k=n-m$, $c=k+1$, $f=n-4-2[3\mid n]$,
$\epsilon=[2\mid n]$, $G=2f-k\epsilon$,
$D=cm+G-k(m\bmod 2)$. The loss gap has endpoints
$M=2c+6$, $H=m-6$, and $a=m-M$. Put $d=b+1-c$ and let
$\pi$ round upwards to parity $\epsilon$.

The only changes concern the five-step grid estimate, the initial
arc, the midpoint test and a disjoint contribution in the endpoint
case. The order of the argument is important. Closure and the bound
$y\le1$ on the number of smooth outliers follow from the omitted-row
counts before any character is used.

## Keep one site per interval

In the [grid count](pencil-grid.md#a-finite-closed-grid) take $t=5$.
Even with one smooth outlier, $h\ge u\ge59$. If $r$ counts nonempty
intervals across the $k$ exterior points and $L$ lists the gap costs,
then $r\le3k$ and $2\sum_{j\in L}j+r\le kh$. The extra $r$ is valid
even when both ends of an interval are marked tangencies. The
number of marks is $B/2=|L|+r$. At most $3k(j-1)$ gaps have each
cost $2\le j<5$. Thus
$$5B\le kh+9r+60k\le k(h+87).$$
[The transfer lemma](orchard_fibre_bound.lean) now uses
$H_0=5B-87k$. All other spectral inputs are unchanged.

## Certifying the interval

For $x$ in the generated coset, the original sine comparison gives
$d_x\ge R\sin(|\psi_x|/2)$. When $2b^2<R^2$, the arguments on
$A_0$ already lie in an open semicircle about zero. Otherwise put
$$v=c+\epsilon,\qquad w=v+2\lfloor(G-m\epsilon)/a\rfloor.$$
We check
$$
 b<R,\qquad v^2+w^2<R^2,\qquad
 (2b^2+vw-R^2)^2 < (R^2-v^2)(R^2-w^2).
$$
Indeed the translation from the smallest to the largest argument
of $A_0$ is nonzero by nonconstancy and has loss at most $2b<H$.
There are at least $a$ directed representations. Both ends of each
belong to $U$, because a translation in its subgroup preserves
each coset and there is at most one smooth outlier. A point is
charged at most twice. Among the representatives some pair has
combined total degree above the two mandatory $\epsilon$ terms at
most $w-v$, by parity. Convexity of arcsine and the row bound give
circular distance at most $2\theta$, where
$\theta=\arcsin(v/R)+\arcsin(w/R)$. The tests give
$\theta<\pi/2$ and $2\arcsin(b/R)<\pi-\theta$ by taking cosines.
The raw spread $L\le4\arcsin(b/R)$ cannot be the long way around.
Thus $0<L<\pi$.

As before keep every point between these extremes, and let $s$
be the count outside. If $q$ is the larger endpoint excess, put
$t=c+q$ and $\alpha=\arcsin(t/R)$. We now use $\alpha<\pi/2$.
When $2s<a$, a low-loss translation has an internal representative
even after losing two incidences per omitted point. Otherwise
one endpoint alone has degree at least $q$, so
$$
 t\le t_*=\min(b,c+G-s\pi(d)-(m-s-1)\epsilon).
$$
The scan verifies $t_*^2+(b+1)^2<R^2$ in this range. A point with
two internal neighbours at displacement at least $L$ has
$|\psi_x|\ge\pi-2\alpha$, so $d_x\ge\sqrt{R^2-t^2}>b+1$.
This recovers the $3s+j<2a$ argument, including $(77,62)$.

The outside bound using $3t-4t^3/R^2$ still holds. In the case
of two low-loss differences the interval has $L\ge2\pi/3$, so
$\alpha\ge\pi/6$. For $\alpha\le\pi/3$ apply the original sine
comparison to $2\pi-6\alpha$. At larger $\alpha$ the claimed
lower bound is nonpositive. The common-partner argument needs
only $L<\pi$.

## Recovering missing points at one endpoint

Use the [endpoint notation](fibres-80.md#common-label-at-an-endpoint)
with $X,Y$ of sizes $A',B'$ at $0,L$. The lower bound on total
failures in that argument can be increased by $3J$ where
$$ J=\sum_{y\in Y}|(\kappa-y-X)\setminus X|.$$
Indeed the two possible orderings at $X$ lose $2J$ successes
and the pivots in $Y$ lose $J$. If the failure budget forces
$J<B'-1$, then $J=0$ by [stabilizer rigidity](deep_cut_96.md#the-common-label-is-an-endpoint).
For completeness, some $y_0$ preserves $X$ by reflection. For
translation stabilizer order $l$, at most $l$ rows preserve $X$
and every other row loses a multiple of $l$. A positive loss
thus costs at least $l\max(1,B'-l)\ge B'-1$.

Suppose also $2B'>A'$. Then $l\ge B'$ divides $A'$, so $l=A'$.
The companion coset $\kappa-X-X$ has exactly the $B'$ originals
of $Y$ since its character label is $L$. Each of its $A'-B'$
missing points completes $A'$ ordered pairs of $X$. Remove at
most $A'$ diagonals overall. For each missing point, each of the
$k$ exterior originals can use only one unordered pair on an exact
line, the line through the two given points. This adds
$$[(A'-2k)(A'-B')-A']_+$$
ordered defects internal to $X$, disjoint from the original charges.
The only case that needs this addition is
$(n,m,s,A',B',q,u')=(76,60,1,38,21,3,3)$.
It adds $64$ to a charge of $107$ with $G=128$.

## Replay

[OrchardFibre.early](orchard_fibre.lean) checks 41 size pairs by
kernel reduction. Its implication uses the hypotheses of
[Frame.Ready and Frame.Spectrum](orchard_fibre_bound.lean) and
the external reduction to a pattern. The real geometry, character
and classification of successful pairs remain mathematical inputs.

Run `python -B triples/audit_fibre.py`. The [independent replay](audit_fibre.py)
tries every integer value of $B$, all degree splits for the new
arc test and every admissible rigidity loss where needed.
It checks 14,300 order comparisons and 4,728 levels, retaining
662 arcs with 1,084 endpoint and 1,499 interior counts in the
new range. It separately replays the 17 earlier pairs at 80–89.
