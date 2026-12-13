# Sharing the cost of four regular corners

Use the same two systems and the same [middle flag](threshold-240.md)
convention as at 240, including the cut at the rejecting end of a
single with no adjacent conflict. Use the [ordinary transfers](threshold-246.md)
with the prices below. All estimates are on the mean. No parity
bonus is used. We give an argument for real incidences. The
[endpoint checks](check_ring_rates.py) verify its numerical inequalities.

## The reserve

Keep $H=2+p/2$, $18\le p\le27$ for six directions, and $H=9/2$
for the cover. In this order take
$$
 (q,s,a_0)=((H-2)/2,(H-5)/4,3/2),\qquad
 (q,s,a_0)=(H/2,(H-3)/4,0).
$$
Put $r=q-s$ and $z=0,1$ in the respective accounts. The cost bound
for a full regular corner (all four exterior neighbors G) is still
$R_0=3+2(H-2)+z+q+r-\delta_0$, with $\delta_0=3/2,3/8$.
We reserve $R=R_0-\Delta$ per failed sector, with
$$ \Delta=3/2,\quad 1/4\quad\text{respectively}. $$
Use the previous bounds
$$
 G=3+3(H-2)/2+r,\quad T=H+1+q,\quad U=3+(H-2)/2+r,
$$
$$
 C=3+3(H-2)/2+z+q+r/2+a_0,\qquad K=H+1+z+2r.
$$
These cover three consecutive G letters, two with an exceptional
neighbor, at most one, split three, and at most two without an
exceptional neighbor respectively. Write $h=G-T$.

| Account | $\beta$ | $\eta=\beta/2-h$ | $Q_0$ | $d$ | $c$ | $a$ |
|---|---:|---:|---:|---:|---:|---:|
| Six | $r+6$ | $3-r/2$ | $\beta/2+3/16$ | $3/8$ | $\beta/2$ | $0$ |
| Cover | $5/2$ | $3/8$ | $3$ | $5/4$ | $35/16$ | $15/16$ |

The special request is $B=R-G+\beta/2$. Use $D=(3(R-G)+\beta)/4$
and $F=1+4G-3R-\beta$. Single and double apex rates are $c,2D-c$
per request. As at 240, $Q_0$ and $d$ are upper bounds for
$1-R+G+T/2-\beta-F$ and $2Q_0+T-R$. Thus the ordinary vertices,
including those with several failures, still fit $F$. Keep the
[mixed request proof](threshold-246.md#a-single-boundary-request-and-a-single-apex-request)
with fee $a$. A regular vertex of several failures has at most three
possible G letters. If there are three they are consecutive, since
two failed sectors then share a ray. With no exceptional neighbor
charge $\max(G,K)$. The 3,648 masks per evaluation still leave
$\beta/2$ for each unused side, the same provision for mixed fees
and the common path end, and the following **additional** amount
at each failed sector.

* Reserve $3\Delta$ if both adjacent neighbors are regular.
* Reserve $\Delta$ if just one is regular.

On a face of length $j\ge5$, $R(3j-12)$ covers even the new loss at a
full corner, since $\max(\Delta,2B+T-R+a,2a)\le3R/5$ per corner.
Keep the [two boundary request rules](ends.md#fitting-the-requests).
With at least two exceptional corners no regular corner is full.
For a special center opposite an exceptional vertex use
[the same argument](threshold-246.md#prices) with $h\ge2\eta$ and
$s\ge\eta$. With just one exceptional corner that is neither special
nor making special requests, a full opposite corner has G flanks.
There are no apex requests at its two adjacent regular corners,
since an apex request across the edge to the exceptional corner also
requires a regular endpoint there. The two single-failure allowances
leave $2(R-G-Q_0)\ge\Delta$ in total. A multiple failure already
provides $\Delta$. The remaining cases are a regular quadrilateral
and a special quadrilateral.

## One transfer through a split vertex

On a special quadrilateral $XWYZ$ take $X$ special with the three
triangles $XWA,XAB,XBZ$. Call $W$ or $Z$ type A if it has one
failure, three G letters and the special request. Use the exterior
slots in the cycle $W,A,B,Z,Y$. At each of the first four vertices
they are a shared apex, a middle letter and the next shared apex,
whenever the corresponding sectors are triangular. Full at such a
vertex means all three are G, with no additional failure. At $Y$
it means four G.

First suppose $Y$ full and just one of the four blocks deficient,
at a vertex $w$ with two G letters. They must be the flanks $v,v'$,
with a D middle $t$. We need $\beta+\Delta$ in total relative to
charging $G$ on all four blocks. At $t$ at least one flank beyond
$v,v'$ is D, since $w$ alone with its opposite cannot supply two
consecutive D. Each D flank gives the
[free singleton end](threshold-252.md#unused-singleton-ends) at
the full neighbor on that side, worth $2s$. With both flanks D
neither isolated letter at $w$ needs a three-D reservation. The
saving $h+q-r+4s$ suffices.

With one D flank the order at $t$ is, up to reflection,
$$ v,w,v',g,b,e $$
where $v,v',g$ are G and $w,b,e$ are D. All are regular, since
each touches a G vertex. There is one failed sector, between $b,e$.
The four consecutive D neighbors at $v$ give a singleton, so no
three-D reservation is needed there. At $w$ the token cost is at
most $r+a_0$. The missing amount after one free end is
$$ L_0=\beta+\Delta-h-2s-(q-r-a_0). $$
Call $t$ linked when asked to furnish this amount. Its isolated D
ray $w$ determines the block and its unique exceptional neighbor
$X$. Thus it can be linked only once.

If $e$ proposes to $t$, the proposal is rejected at the isolated G
letter. The end $(e,v)$ is free by the
[second end argument](threshold-246.md#using-both-available-ends).
Indeed the adjacent edge of the proposal's support beyond $v$ goes
to $w$, a D vertex, so no adjacent conflict can use this end. A
double alone uses the rejecting end. This argument only requires
the proposing block at $e$ to have length at least three. If $e$
does not propose there is no arrival at $v$ at all, since $w$ is
isolated. Including $L_0$, the cost at $t$ is therefore at most
$$ C-a_0+L_0-2s\le C,\qquad C-a_0-r/2+L_0\le R $$
respectively. These bounds allow $q$ for the pair $v',g$. If $b$
proposes, it supplies the only arrival at the pair. Acceptance saves
$q-r/2$ in either case. An unlinked split costs at most $C$ and has
the same acceptance rule.

## A regular quadrilateral

The [four-corner obstruction](ring.md) forces at least one nonfull
corner. A multiple failure already pays for the other three. For a
single failure use the following savings relative to $R_0$.

* At most two G letters save at least $4\Delta$, even allowing any
  apex requests, by $\max(K,T+c+a,3+2(c+a))\le R_0-4\Delta$.
* Three consecutive G save at least $2\Delta$ by $G+c+a\le R_0-2\Delta$.
  This corner cannot be the only nonfull one. A missing exterior
  flank is shared with a neighbor.
* A split costs at most $R$ including any link. Each adjacent full
  corner proposes along that side. On the isolated side this gives
  the bound $C$, on the side of the pair the bound $R-q+r/2$.
  Both are at most $R_0-2\Delta$. With both neighbors full use
  $C-q+r/2\le R_0-4\Delta$.

Consequently a lone nonfull corner saves $4\Delta$. If there are
several and a full corner, two different nonfull corners border a
full one. If none are full every corner fits $R$.

## A full corner opposite the special center

If $W$ or $Z$ has several failures, its unused side toward $Y$
and its extra $\Delta$ pay for any debt at the other end and at
$Y$. Otherwise both have only the special request. A failure at
$A$ or $B$ saves a whole $G$ at $X$. We can now assume all four
blocks have just their prescribed failures. The debt is
$\beta+\Delta$. The [pentagon obstruction](pentagon.md) excludes
four full blocks.

At most one G in a block saves $G-U$, and another block must be
deficient too, since full neighbors force both flanks G. Thus
$G-U+h$ suffices. Assume every deficient block has two G. Each
saves $h$ before any refinements. Write $I=r/2+a_0$ for the cost
of one isolated G letter with at most one arrival, including any
three-D reservation.

* Four deficient blocks suffice. With three take a deficient block
  next to a full one, allowing $Y$ as a full neighbor. If the missing
  letter is the shared apex on the other side, the consecutive pair
  accepts from the full neighbor and costs at most $r$. If the middle
  is missing, a D flank toward the full block gives $2s$. Otherwise
  the other flank is D. The G on this side has four consecutive D
  rays and costs zero at the block, since the adjacent deficient
  block cannot propose and the missing middle is isolated. Thus the
  saving is at least $3h+\min(q-r,2s,q-I)$.
* Two nonadjacent deficient blocks each have a missing middle and a
  free end. With two adjacent deficient blocks and a shared missing
  apex, each pair accepts from its full neighbor. The missing apex
  cannot itself propose. Indeed the rays there include in order a
  G middle, the two adjacent block vertices, and the other G middle.
  A proposal requires the remaining two letters G. Then all six
  neighbors are regular and every sector is triangular, including
  the one between the two block vertices. This contradicts the
  missing apex being D. Hence the saving is $2(h+q-r/2)$.
* If the two adjacent blocks have missing middles, the common G
  apex costs zero at both blocks by the four consecutive D rays and
  absence of arrivals. If either D flank faces a full neighbor there
  is a free end there. Otherwise the two D flanks face the common G
  apex, which then has six D rays. A singleton end at that apex on
  either block is free. Indeed the isolated G there has no flags
  or rejections and no incident G edge can require a designation.
  This gives $2(h+q-I)+2s$.
* One deficient block is exactly the transfer through $t$ above.

## A nonfull corner opposite the special center

As before, a multiple failure at $Y$ pays from its unused sides.
With one failure an apex request there pays simultaneously with
a debt on the other side by $T+c+a+\beta/2\le R$. Without such a
request and with at most two G at $Y$, use $K+\beta/2+\eta\le R$
unless both ends are A. In that case the
[relaxed pentagon obstruction](threshold-246.md#the-two-middle-letters-at-the-opposite-corner)
forces a saving $h$ at $A$ or $B$ and $K+\beta-h\le R$. Three
consecutive G cannot face two A ends. Use $G+\beta/2+\eta\le R$.

It remains to handle a split at $Y$. Write its order as
$v,w,v',g,b,e$ as above, where $e,b$ are the two ends of this
special face. Both flanks $v,g$ are G. Thus no apex request can
occur across either flank. An end with several failures releases
$\beta/2$ at its unused side, and one with at most one G saves
$G-U\ge\beta$ relative to the A price. Such an end already covers
the debt at the other. Hence we may use $\beta/2$ at an A end and
$\eta$ at a two-G end. Only the former proposes.

### The isolated side does not propose

The total needed beyond the split price, allowing for acceptance
on the pair, is at most
$$ N=\max(2\eta,\beta/2+\eta-q+r/2)\le\min(h,2s). $$
A deficiency at an interior neighbor therefore suffices. Otherwise
$e$ has a missing middle between G flanks. A D flank beyond that
middle toward the interior gives a free end. If the D flank is
toward $v$, the letter $v$ at $Y$ costs zero by four D neighbors
and the absence of arrivals. For unlinked $Y$ use
$C-a_0-r/2+N\le R$. For linked $Y$ the latter flank cannot be D.
Indeed at $v$ the order is $a,w,Y,e,u,b'$ with $a$ the full
neighbor from the earlier transfer, $u$ the missing middle at
$e$ and $b'$ the next G in the full block of $a$. This $b'$ is
the flank in question.

### The isolated side proposes

Now the split costs at most $C$ including a possible link. For two
A ends and for just $e$ of type A the totals before any further
saving are respectively
$$ C+\beta-q+r/2,\qquad C+\beta/2+\eta . $$
In either case two interior deficiencies, a block with at most one
G, or one missing interior middle between full neighbors suffice.
In the last case use $h+2s$. These settle the two-A case, since
some interior deficiency is compulsory there.

With only $e$ of type A, consider one deficient interior block
adjacent to $b$, the other interior block full. A shared missing
apex leaves a pair at the deficient interior block accepting from
its full neighbor, saving $h+q-r$. With both middles missing the
common G costs zero on both sides. This saves $h+2(q-I)$, in
addition to having already priced $b$ as a two-G block. Both
amounts suffice.

Finally suppose both interior blocks are full. Vertex $b$ has a
missing middle. Use $2s$ at the full interior neighbor or at
$(Y,g)$, according to the D flank. At $Y$ the pair $v',g$ has no
arrivals and its flag is unproposed. The free end on this side
is justified as in the [paired proof](threshold-246.md#the-two-middle-letters-at-the-opposite-corner).
We can save at least $\min(q-3,2s,q-I)$ more for six directions.
For the cover the first $2s$ already suffices.

* An inactive flag saves $q$ unless on a wholly flagged skipped
  support. On a [skipped support](six.md#wholly-g-supports-flagged-at-every-edge)
  with $d$ edges, $l$ paired tokens and $f$ singles, $d\le2l+f$.
  Thus $3(d-l/2)\le(9/2)l+3f$ and each single releases $q-3$.
* A double on the pair makes $g$ a singleton center, since the
  opposite apex is opposite $b$. At $b$ this G costs zero, with
  no proposal from $Y$ or the isolated middle. The other letter
  costs at most $I$.
* An adjacent conflict without a double gives a free end at $Y$
  at one of $v',g$. Its only flag does not claim, and there is no
  rejection. At $v'$ the order starts $w,Y,g,d'$ with $d'$ G by
  absence of a double. Thus only the support through $Y$ can be
  a singleton and there is no common designation. The same holds
  at $g$ by reflection. If the end at $g$ was already spent,
  use the zero cost at $b$ from that singleton instead.

## Disjointness and prices

A first free end is at a full block or an unproposed pair, beside
a block with a missing middle and one exceptional neighbor. That
adjacent D letter and its exceptional neighbor identify the use.
For a second free end $(e,v)$ the adjacent letter is the linked
vertex without an exceptional neighbor. Its isolated D ray identifies
the earlier use. The extra end at the pair $v',g$ is internal to this
last calculation, and we explicitly exclude reuse at $g$. A transfer
at a common G with six D neighbors is determined by the unique
exceptional neighbor of the block furnishing the end and by the
adjacent deficient block. No end is a middle-flag end from the
[previous proof](threshold-240.md). At a possible common designation
we retain the [two-transfer bound](threshold-252.md#unused-singleton-ends)
$8s\ge2s+3+4s$. The payment through a linked vertex was included
in its split price before settling its own face. An extra saving by
acceptance there concerns the pair, not the isolated letter.

With $A_0=1+G+T-F$ and $B_1=1-R+2G-F$ the rich-line deductions use
the [same formula](six.md#regular-and-exceptional-costs). The cover
has $\alpha=8R+2F=91$ and $4\alpha+24R=664$, with deductions
$377,3075/4$ at four and five. Thus for
$\delta=2[3\mid n]$, $Q=n-\delta$,
$$ \overline{J_9}\le91Q-664-377t_4-75X. $$
For six directions $\alpha=19H-18$ and $4\alpha+24R=142H-186$.
Using even the rich-line allowance through 248 leaves margin at
least 62. The demand is
$$ n^2-21n+98-(19n/2-71)p+(20+19p/2)\delta. $$
In particular $H_{18}=n^2-192n+1376+191\delta$.
