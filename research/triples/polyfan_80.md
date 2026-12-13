# Two refinements at an ordinary triangle and a boundary ear

Assume a violation of the orchard bound with $80\le n\le119$.
Use the letters, charges and matching rules of
[the sector completion calculation](polyfan_close.md).
In particular every support has at least 28 vertices, $u=(p-6)/2$
and all the deductions at the ends of boundary edges are unchanged.
The following refinements give a stronger lower bound for the same
sum over integral pieces. They do not by themselves exclude every
violation in this range.

## A triangle with two ordinary apices

In the e entry for an RX edge split the code R2. Use RJ if the
triangle with the other R vertex has an ordinary apex on the opposite
side of the RR edge. Retain R2 in all other cases previously called
R2. This is visible at either R vertex. At X enumerate both choices
and use the same choice on the two edges of the triangle. Thus the
e entries still cancel.

## The two ends of an ear

Consider a G vertex $A$ with a maximal run of exactly two G neighbors.
Its cyclic order can be written
$$
 O,U,V,O',D,E ,
$$
where $D,E$ are that run and $O,O'$ are R. All these neighbors are
regular since $A$ is G. The flags on $AE,AD$ at $O,O'$ are single
and $A$ is inactive. In fact two G letters with an R on each side
leave only two further positions.

**The vertices $D,E$ are either both live or both inactive.**
The triangle across $DE$ from $A$ has a regular apex. If it is G,
each of $D,E$ has a run of at least three G neighbors. Otherwise
the consecutive G neighbors $A,E$ of $D$ are flanked by R on both
sides, and the same holds at $E$. Thus the flag $AE$ has one live
end exactly when $AD$ does. This conclusion concerns the original
triangles, before any deletions. If $A$ has two distinct runs of
length two, apply it to each run separately.

### Matching the status of the two ends

In the a entries at RR edges, split the G mark 4. Use 6 for a
mark 4 whose single flag has a live other end, and retain 4
otherwise. At the RR edge read 6 as 4 in all previous rules,
including the g pair. Add a new signed entry **live24** as follows.

* At the RR edge add one per matched pair 26, in either order.
* At an R vertex subtract one per m24 incidence whose single
  flag has a live other end.

These entries cancel. For example, an m24 at $O$ with single flag
$AE$ means that $U$ is G and $V$ is R, since $AU$ has a double
flag. Then $VO'$ is an RR edge with apex $A$ and marks 2 at $V$
and 4 before splitting at $O'$. Conversely at such a 24 pair the
G neighbor $U$ past $V$ has $O$ of type R on its other side.
The G neighbor $D$ past $O'$ has $E$ of type G on its other side.
This recovers the displayed order and the m24 at $O$. The two tests
for a live other end agree by the preceding observation.

### A restriction on ordinary rays

For a single flag with exactly one inactive end, take its R apex
$O$, the inactive end $A$ and the live end $E$. At $O$ inspect the
ray opposite $E$. Add one **+earX** if it goes to an ordinary
vertex and both sectors next to it are triangular. Otherwise
subtract one. In cyclic indices $i,i+d$ for $A,E$ with $d=\pm1$,
the inspected ray has index $i-2d\bmod6$.

The sum of these entries is nonpositive. Indeed the inspected
flags come in pairs $AE,AD$ as above. Suppose both contribute
positively. In the order at $O$ the neighbors $E,A,U,X,B$ are
consecutive with $X$ ordinary and both $OUX,OXB$ triangles. Here
$U$ is identified from the triangle $OAU$ at $A$, and $B$ is
opposite $A$. At the regular $U$ the neighbors $X,O,A,V$ are
consecutive by the triangles. Thus $X,U,V$ are collinear.
The ordinary $X$ has consecutive neighbors $U,O,B$, so $U,X,B$
are collinear as well. In particular $B$ belongs to the support
$UV$. Reflecting at the other end gives a point $B'$ on the same
support, opposite $A$ at $O'$.

But $B,O,A,O',B'$ are consecutive on the support $OA$, by opposite
rays at the three regular vertices $O,A,O'$. Hence $B,B'$ are
distinct. The support $UV$ does not contain $A$, by the triangle
$AUV$. The two supports cannot share both $B$ and $B'$. This proves
the restriction. No multiplicity assumption on $B$ or $B'$ is needed.

## Two failures across a triangle

Use a further nonnegative price **+stripe**. At an R vertex $O$,
consider a triangular sector with consecutive neighbors $C,D$
both R. Apply the following rule in both orientations. If the
neighbor immediately before $C$ is G with mark 5, add one when the
sector immediately after $D$ fails and subtract one otherwise.
Additionally, once per unoriented triangular sector with these
two R neighbors, subtract two if both adjacent sectors fail.

To check the sign, group the oriented entries at the edge $OC$.
Its two sides are the triangle $OCD$ and a triangle with G apex.
A 5 on the latter can only match another 5 by
[the G pair list](fan-stars.md#flags-and-g-sectors).
Thus both $O$ and $C$ give an oriented entry. A positive total is
possible only when both of the faces across $OD,CD$ from $OCD$
are nontriangular. Then the sector at $D$ between $O,C$ has the
required subtraction of two. This sector determines the edge $OC$
uniquely, so no subtraction is needed twice.

## Prices and verification

Use the [integer price table](polyfan_80.csv) with linear
interpolation between the following columns. The high-ray price
is still $A_p=3+5p/2$.

| $p$ | $X_p$ | $E_p$ |
|---:|---:|---:|
| 7 | $-9/4$ | $67/4$ |
| 10.75 | $-81/16$ | $283/16$ |
| 11 | $-37/8$ | $141/8$ |
| 11.25 | $-69/16$ | $141/8$ |
| 13.5 | $-39/8$ | $75/4$ |
| 13.75 | $-537/112$ | $151/8$ |
| 14 | $-36/7$ | $134/7$ |
| 14.25 | $-345/64$ | $621/32$ |
| 21 | $-147/16$ | $207/8$ |
| 24 | $-39/4$ | $57/2$ |

All new signed entries cancel or have nonpositive total. Neither
new one-sided count uses the Euler allowance. Therefore the
[earlier summation and high-line calculation](polyfan_close.md#the-resulting-prices)
give, with $f=n-4-2[3\mid n]$,
$$
 \sum_{\mathrm{integral\ pieces}}(6v-pj+6p-18)
 \ \ge\ n(n-1)-(2+X_p+4E_p)f+12E_p .
$$
The minimum margin of the high-line comparison divided by $v$ is
54 at $(p,r,v)=(7,5,6)$.

Run both checks from the repository root.

```text
python -B triples/polyfan_80.py
python -B triples/polyfan_80_audit.py
```

The [first check](polyfan_80.py) refines the earlier rows and
performs 65,370 local integer comparisons. The
[independent check](polyfan_80_audit.py) reads only the CSV and
rebuilds all orientations, with 100 RR end types and 658,310 local
integer comparisons. Both verify the same 61,460 high-line
comparisons by different minimizations. The optional SciPy
proposal is separate. The incidence arguments and the matching
of the new entries are external to these arithmetic checks.
