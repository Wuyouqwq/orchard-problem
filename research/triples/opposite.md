# A short path on the other side of the conflict

This changes the nine-unit cover of [228](two-sided.md). Use the
same cuts, proposals and primaries. Prices are in half units in
the mean of the two systems unless we specify their sum. The
[local comparisons](check_exposed.py), [exterior slots](audit_exposed.py)
and [ray counts](audit_twins.py) verify the costs. As before the
geometric incidences are hypotheses for the numerical theorem.

## The second payment at a D flank

Use the [missing-middle case](exposed.md#a-missing-middle) with
both neighboring blocks full. At a D flank take the order
$a,w,t,e,u,b$ at $v$ from the [two-sided proof](two-sided.md).
Here $t$ is the missing middle at $w$, $a$ proposes to $w$ on
$vb$ and $a,v,e$ is a singleton. Start with the usual free
$2s$ at $(a,v)$, where $s=3/8$. We claim an **additional** $s$
in this direction. If $e$ proposes towards $t$ on $vu$, allow
another $s$ in the reverse direction as well. In that case both
$(a,v)$ and $(e,v)$ have their ordinary $2s$ free.

* If $e$ does not propose, take $s$ at $(e,v)$. For $u$ D the
  letter $v$ is isolated at $e$, and only $u$ can send a rejected
  proposal there. For $u$ G the letter $v$ ends the block at $e$.
  The continuation beyond $v$ on $uv$ meets $w$ D. Thus at most
  one primary is possible. In either case $t$ cannot send to $e$
  at $v$. The ray $w$ at $t$ is isolated and at a D flank the
  letter $v$ is an isolated G. We make no claims at unproposed
  pairs in the argument for a split opposite the special vertex.
  The reverse use requires a proposal from $e$. Also $b$ is G,
  so there is only one choice of a rejecting neighbor of $a$ here.
* If $e$ proposes and either single is inactive, the unused
  allowance in the **sum** is at least
  $2(15/8)-2(3/4)-1/2=7/4$. This covers both uses, even allowing a
  simultaneous middle-double credit. The isolated rejecting end
  identifies the claim.
* With both active the [opposite four-letter block](two-sided.md#proposals-from-both-sides)
  at $c_*$ is $H,b,u,H'$. The two internal letters release at
  least $s$ in the mean after the middle charge, as there. The
  middle $bu$ has opposite apex $v$ G. We now recover at least
  another $1/2$ in the mean from the two opposite cuts.

For the last assertion work in the **sum**. Along the first
support we have the successive vertices $H,b,v,t$ with $t$ D.
The proposal on $vb$ was a rejected single cutting at $b$.
In the other system the flag on $Hb$ at $c_*$ is marked by
this conflict. It cannot pair towards $v$ since the triangle
$vbu$ has G apex $u$. It cuts at $b$ or $H$ by the
[span rule](overlap.md#centers-of-conflicts). Indeed the edge
$Hb$ has a G apex on the other side, and in a pair the farthest
possible other mark is two positions from $b$. No other token
on the chosen side can cut at $v$, and if the cut is at $H$
no other token can cut at $b$. The path towards $t$ therefore
costs at most four out of $9/2$.

No short credit is pointing from this cut into this path.
There is no double at $bu$, so $Hb$ has no middle-double credit
towards $b$. A rejection of the outer proposal at $H$ points
towards $H$, away from $v$. In that case the next letter past
$H$ on this support is D, so the single cuts at $b$.
A paired flag beyond $H$ likewise points away from $b$ for
any outer credit. When a pair cuts at $H$, it uses both incident
edges, leaving no additional flag on that side at the cut.
The far end $t$ is D. The same reasoning for $H',u,v,w$ gives
two different paths, each saving at least $1/2$ in the sum.
A charged path determines its final D and the preceding two G
letters, hence the original rejected flag and its conflict.
Two charges cannot face each other across the path. Its other
end would have to be a G cut. The credits use neither retained
interiors nor the six-direction account.

This proves the additional $s$ per use since
$s+1/2\ge2s$. The use for a missing middle with a single D flank
also has the order $a,w,t,e,u,b$ at that flank. When $e$ sends,
the ordinary second free end is available by the
[second-end argument](threshold-246.md#using-both-available-ends).
The intervening $t$ is then a split with no exceptional neighbor.
Its isolated D ray identifies the unique transfer. With two D
flanks $t$ is not such a split. The two-sided bound already
allows the reverse demand in the case of two sending ends.

## Prices and faces

Keep $q=9/4$, $r=15/8$, $I=3/16$, $G=69/8$, $T=K=31/4$,
$U=37/8$, $h=7/8$, $R_0=51/4$. The new prices in the
[exterior comparison](exposed.md) are
$$
 \Delta=7/8,\quad R=95/8,\quad\beta=33/8,\quad
 c=31/16,\quad 2D-c=5,\quad B=85/16,\quad Q_0=7/4,
$$
$$
 F=-17/4,\quad d=1/2,\quad \eta=19/16,\quad
 L=3/2,\quad m_0=5/8.
$$
These give $\beta+\Delta=5$. With both D flanks use
$h+6s+q-2I=5$. With one D flank use
$h+2s+q-2I+L=5$. The second payment above funds $s$ of $L$
in either case at a linked split. If $e$ sends, also use $2s$
at the second free end. Thus the split prices become
$$ C_0=10+L-s=89/8,\qquad C_1=10+I+L-3s=169/16 .$$
As before subtract $a_0=q-r/2=21/16$ on acceptance at the pair.
For a shared missing apex $2(h+a_0)+m_0=5$. Charge this at the
[isolated opposite letters](exposed.md#a-missing-shared-flank)
also if needed when the opposite corner is a split. The triangle
between the two blocks determines a unique requester. Four
deficiencies have **two** exposed blocks, the first and the last,
since both see the full opposite corner. Three deficiencies
still have two. The other savings are those at 228.

Use the multiple-failure reserves at 228, increasing the release on
two special boundary requests on the same sector to $3/4$.
A missing or nonspecial request saves this much. On a long face
use the surplus per corner. On a quadrilateral each of the two
$G$ allowances pays for one release or one single-failure deficit
$2B+T-R\le G$. The [independent check](audit_twins.py) uses
19,992 choices in 3,648 pairs of masks. A single mixed request
still satisfies $U+B+c\le R$.

On a regular quadrilateral with one nonfull corner, no apex
request at that corner is possible. The other endpoint would
also receive the request. Thus $T$ suffices in place of $T+c$
for the fourfold saving and $C_1-a_0\le R_0-4\Delta$.
When at least two corners are nonfull, $T+c$ fits the twofold
saving as does $G+c$. Keep the other regular comparisons.

For at most two G opposite a special center, $K+\beta\le R$
without a link. With a link and two type A ends allow four
arrivals on the opposite isolated letters, then use the interior
saving $h$ by the [relaxed obstruction](threshold-246.md#the-two-middle-letters-at-the-opposite-corner).
Thus $H+2+4I+m_0+\beta-h\le R$ at $H=9/2$.
With at most one type A use the same bound with $\beta/2+\eta$
in place of $\beta-h$. The one-sided, nonspecial and exceptional
comparisons use the same inequalities as at 231.

At a split opposite the special center the maximum remaining
debt is $31/16$. A missing middle in either interior block saves
at least $h+q-2I$ as there are at most two arrivals. A single
deficient interior pair with the other interior block full saves
$h+a_0$ if the adjacent end also has two G. With two interior
pairs and a shared missing flank take $2h+m_0$. If their missing
flanks are on the outside, both ends are deficient and the debt
is at most $C_0+2\eta-R\le2h$. With both interior blocks full
a deficient end saves $q-I$ in addition to its basic saving,
enough without taking an unproposed pair's free end.
The [slot check](audit_exposed.py) checks all these bills with
the split linked and unlinked.

Finally $8R+2F=173/2$ and $4(8R+2F)+24R=631$. Deductions
at four and five are $344$ and $1425/2$ respectively, giving
$$ \overline{J_9}\le173(n-2[3\mid n])/2-631-344t_4-71X. $$
The residual charges still fit $4\cdot54\le344$ and
$160\cdot54\le71\cdot136$.
