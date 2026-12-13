# A two-sided credit at an exposed singleton

Keep the six-direction calculation of [231](exposed.md). This note
changes the nine-unit cover. As before all entries are in half units
in the mean of the two systems, except when the sum is specified.
The ordered incidences below are part of the real-plane proof. The
[price comparison](check_exposed.py), [exterior slots](audit_exposed.py)
and [separate ray and request check](audit_twins.py) test their costs.

## The shortfall at two D flanks

Use $q=9/4$, $s=3/8$, $r=15/8$ and the credit $\tau=3/4$ on
a [rejected proposal](short-payments.md). For a single arrival at
an isolated G use $I=r/2-\tau=3/16$. Put
$$
 R_0=51/4,\quad \Delta=5/8,\quad R=97/8,\quad
 G=69/8,\quad T=K=31/4,\quad U=37/8,\quad h=G-T=7/8.
$$
The target on a special quadrilateral with a full opposite corner
is $\beta+\Delta=9/2$ with $\beta=31/8$.

Take a single deficient block at $w$ as in the
[missing middle case](exposed.md#a-missing-middle). Its two isolated
G letters have a D middle $t$. Both neighbors of the block are full.
If **both** flanks at $t$ are D, the two ordinary free ends and the
one-arrival costs give
$$ h+4s+q-2I=17/4. $$
We need $1/8$ more at each of the two isolated letters. We prove this
at one of them, $v$, allowing for a second use of the same singleton
in the opposite direction.

Write the order at $v$ as
$$ a,\ w,\ t,\ e,\ u,\ b . $$
Here $a$ is the full neighbor proposing to $w$ on $vb$, and $e$
is the D flank at $t$. Thus $a,w,t,e$ are D and $b$ is G. Both $w$
and $t$ see $v$ as an isolated G. The three supports through $v$
contain $a,v,e$, $w,v,u$ and $t,v,b$ respectively. The end $(a,v)$
is already used for the ordinary $2s$ saving. In particular $a$
cannot spend a primary at this end. Beyond $v$ on $bv$ the next
vertex is D, and a double alone uses the rejecting end $(w,v)$.

### No proposal from e

The end $(e,v)$ retains at least $s$. If $u$ is D then $v$ is
isolated at $e$. Only $u$ could send a rejected proposal there, as
$t$ cannot propose at $v$. If $u$ is G the only flag at that end
is on $vu$. Beyond $v$ on this support $w$ is D, excluding an
adjacent conflict there. This is an end letter of its block, so
there is no middle-flag payment there. Neither neighbor of this
letter at $e$ can send a proposal to it. The end is sufficient
even after allowing one primary.

The extra amount is needed from the $e$ side only if $a$ sends.
The reverse demand would require a proposal from $e$. Also $t$
cannot be a linked split in the present case. Indeed it has the
two isolated letters on either side of $w$, with D flanks on both
sides. The letter opposite $w$ cannot be G, since that would give
three alternating G and no consecutive D. As shown below this
version of the cover takes no free ends on unproposed pairs.

### Proposals from both sides

Now $e$ proposes to $t$ and $u$ is G. Allow **both** directions of
use, requiring at most $1/4$ more in total. Both proposals are
rejected singles. They lie on distinct supports, each containing
a D neighbor just beyond $v$. Neither can have a double since the
triangle $vbu$ supplies a G apex on the other side.

If either single is inactive, in the sum of the two systems its
budget $2r$ has paid $2\tau$ and at most $1/2$ for a simultaneous
[middle-double credit](threshold-240.md#a-double-on-the-middle-edge).
The remainder is at least $1/2$, paying both uses after averaging.
The rejecting end of this proposal identifies $v$, and $a,v,e$
is the singleton with that proposing endpoint. An inactive token
on either side can be used here only once.

Suppose both singles are active. Their adjacent conflicts have to
be centered at $b,u$ respectively. Write the rays at $b$ as
$$ v,\ a,\ b_2,\ H,\ c_*,\ u . $$
The third G in the proposing block gives $b_2$ G. The conflict
on the next edge $bH$ requires $H$ G and the opposite flag with
apex $c_*$ D. Thus $c_*$ is the apex across $bu$ from $v$.
Reflecting at $u$ gives the **same** $c_*$ and a further G letter
$H'$ on the continuation of $vu$. At $c_*$ we therefore have
four consecutive G letters $H,b,u,H'$. This vertex is regular
since it touches $b$, and it is D, so these four form its whole
G block.

The middle edge $bu$ has an adjacent conflict at each end.
Indeed the other flags are on $bb_2$ at $a$ and its counterpart
at $e$. The transverse singletons are $a,b,c_*$ and $e,u,c_*$.
Of the $2s$ at each of $(c_*,b),(c_*,u)$ at most $s$ each is
used on primaries. The [middle saving](threshold-240.md#a-saving-at-every-four-letter-block)
needs $s$ at only one of them. This leaves at least $s\ge1/4$.
The middle flag at $c_*$ determines its opposite apex $v$ and
the two possible uses there. These two ends are internal letters
at $c_*$, whereas a first or second free end uses an end letter.
Thus there is no reuse across these rules.

## Remaining local prices

In the [notation at 231](exposed.md#notation-and-prices) take
$$
 c=33/16,\quad 2D-c=41/8,\quad B=87/16,\quad Q_0=9/4,\quad
 F=-19/4,\quad d=1/2,\quad \eta=17/16.
$$
Here $0\le\eta\le\beta/2$ and $2\eta\le G$. The exceptional
opposite-vertex estimates at 231 already pay $2\eta$ explicitly.
For mixed requests use $U+B+c\le R$, even with two arrivals.
For at most two letters opposite a special center the uniform
bound $K+1/8+\beta\le R$ suffices.

There are two refinements of the multiple-failure test.

* With regular neighbors at both sides and two apex requests, no
  separate $\Delta$ is needed. The only possible full corner on a
  regular quadrilateral is opposite. Its two neighbors got those
  same apex requests. At one failure either pays $\Delta$ by
  $\max(G+c,3+2c)+\Delta\le R$. A neighbor with several failures
  has a side with no apex request toward the full corner, covered
  by its unused-side reserve. This also handles the case where
  several corners use the new rule, since the neighbors of a full
  corner cannot themselves have two requests on this face.
  With fewer than two requests keep the maximum of the two reserves
  as at 231.
* With two special boundary requests on the same failed sector
  at a multiple failure, release $1/4$ from that pair. On a
  quadrilateral the [opposite-center argument](../../docs/descent/quadrilateral-1022.md#2-the-two-opposite-special-centers-cannot-both-be-extremal)
  supplies $2G$. A possible single failure at the other corner
  needs at most $2B+T-R\le G$, and another multiple failure at
  most another $1/4$. On a longer face charge the $1/4$ to its
  surplus per corner. A missing or nonspecial request instead
  saves at least $1/4$ by $B-\max(\beta/2,Q_0)\ge1/4$.

At two deficient blocks with a shared missing apex the
[transfer through the opposite letters](exposed.md#a-missing-shared-flank)
is $m_0=1/8$, since $2(h+q-r/2)+m_0=9/2$. With adjacent missing
middles $2(h+q-I)\ge9/2$ suffices without another end.

With a single missing middle and **one** D flank use $L=1$
since $h+2s+q-2I+L=9/2$. The intervening split has order
$v,w,v',g,b,e$ as at 231. If $e$ sends, take the
[second free end](threshold-246.md#using-both-available-ends)
$(e,v)$ to pay $2s$ of this transfer. No other demand from the
two-D-flank case above is possible there. The adjacent D ray $t$
at this end is now a split. If $e$ does not send, allow the entire
transfer at the split. The two respective split bounds are
$$ C_1=10+I+L-2s=167/16,\qquad C_0=10+L=11 . $$
Subtract $q-r/2$ when $b$ proposes to the pair. In the
[split calculation](exposed.md#a-split-at-y) a deficient end
between a full interior neighbor and the split, when both
interior blocks are full, saves $q-I$ on its own. The largest
remaining debt is $21/16$, less than $q-I=33/16$. Thus no saving
at an unproposed pair is needed. The other interior cases and all
regular quadrilaterals satisfy the same comparisons as at 231.

The [deduction formula](six.md#regular-and-exceptional-costs)
gives $8R+2F=175/2$ and $4(8R+2F)+24R=641$.
At four and five the deductions are $346$ and $719$. Hence
$$ \overline{J_9}\le175(n-2[3\mid n])/2-641-346t_4-71X . $$
The residual charges fit since $4\cdot54\le346$ and
$160\cdot54\le71\cdot136$.
