# Three reflections, a cyclic projection and a restored cubic

Take a real integral cubic with $m$ original smooth points $A$ and
$k=n-m\ge1$ other originals, including any singular point. Write
$F(n)=\lfloor n(n-3)/6\rfloor+1$. No maximality of this cubic or
assumption about strips is needed.

**A region depending only on sizes.** We have $t_3\le F(n)$ if
$$239k+10200\le70m.$$
Together with the [quarter bound](quarter.md) this gives two
alternative linear tests. The second method below also gives a more
flexible bound when some information on the defect graph is available.
For $k=0$ use the [smooth argument](cubic.md).

**A local region.** Write $d$ for an upper bound on the largest
number of failed completions in a row of $A$, including the diagonal.
One may use $k+1+\Delta$ where $\Delta$ is the maximum degree in the
internal defect graph. Each vertex of this graph is a smooth original,
and an edge is a distinct pair on a line other than an exact triple.
The same conclusion follows from
$$
\begin{gathered}
 m\ge60,\quad m\ge3k+16,\quad 3d<m,\\
 70\min\{md,\ m(k+3)+2k-8\}\le m\big(70(m-k-8)-99d\big).
\end{gathered} \tag{1}
$$
For instance $m\ge60$, $100(k+8)\le31m$, $7d\le2m$ suffice.
For $n=180$ the quarter bound applies at $m\ge147$. At $m=143$,
$k=37$, test (1) works with $d=40$, for instance when $\Delta\le2$.
Neither test settles the remaining configurations of size 180.

## Closing a finite set of possible completions

Work in the abelian group of the smooth real locus. Put
$R_x(y)=\kappa-x-y$. For any nonempty finite set $G$ define
$d_x(G)=|R_x(G)\setminus G|$. Suppose $d_x(G)\le b$ for every
$x\in G$, with $3b<|G|$. Then
$$P=\kappa-G-G$$
is a finite coset containing $G$, closed under completion.

Indeed each original pivot has a successful partner, so belongs to
$P$. Loss under composition of injections is subadditive. For
$a,x,c\in G$ the composition $R_cR_xR_a=R_{a-x+c}$ loses at most
$3b$ elements. Thus $a-x+c\in P$. This proves $R_x(P)\subseteq P$
for $x\in G$. For any $w\in P$ choose $x\in G$ and represent
$R_x(w)=\kappa-a-c$ with $a,c\in G$. Now $w=a-x+c$, so $R_w$
also preserves $P$. Closure under ternary differences follows by
composition. Subtract one member of $G$ to obtain a finite subgroup
$H$. After the corresponding change of $\kappa$, the differences
of $G$ generate $H$, since $P=\kappa-G-G$.
[Lean checks the list and group argument](orchard_reflect.lean).

## No character is concentrated in an open semicircle

Take any nontrivial character of $H$. Its image on $G$ is nonconstant.
Suppose it lies in an open semicircle. Rotate its cyclic labels so
they are in $[0,L]$ modulo $q$, both endpoints attained and
$0<2L<q$. Every successful triple has the same label sum modulo $q$,
including repeated entries.

Choose pivots $x,y$ with labels $0,L$. They have at least
$|G|-2b$ common successful partners. For any such partner $v$ the
labels of $R_x(v),R_y(v)$ differ by $L$ modulo $q$, so must be
$L,0$ respectively. All $v$ therefore have one label $\theta$.
If $\theta$ is distinct from both endpoints we have three disjoint
fibres of size at least $|G|-2b>|G|/3$. If $\theta=0$, the sum
label is $L$ and every successful partner at $y$ must have label
zero. Its fibre of size at least $|G|-b$ is disjoint from the
$L$ fibre of size at least $|G|-2b$, again impossible. Interchange
the endpoints when $\theta=L$.
[Lean checks this argument](orchard_semicircle.lean) for any cyclic
labels satisfying the common sum condition.

## Fourier bound after refilling the original points

Let $B=A\cap P$ have $u$ members, $r=|P|-u$ holes and $\ell=n-u$
outsiders. Assume $G\subseteq B$ and $d_x(B)\le d$ for $x\in G$.
The bound $d$ may be smaller than $b$. Let $D=\sum_{x\in B}d_x(B)$.
After translating as above put $h=u+r=|H|$. For a nontrivial
character $\chi$ let $S=\sum_{y\in B}\chi(y)$. There is $x\in G$
with $\operatorname{Re}(\chi(\kappa-x)\overline S^{\,2})\le0$.
Otherwise the image of $G$ would be in an open semicircle. Thus
$$\sqrt2\,|S|\le |S-\chi(\kappa-x)\overline S|\le2d.$$
The last difference compares $B$ and $R_x(B)$, which have at most
$d$ unmatched terms on each side.

Orthogonality of the characters of the finite abelian group gives
$$
 h(u^2-D)=u^3+\sum_{\chi\ne1}
     \operatorname{Re}\big(\overline{\chi(\kappa)} S_\chi^3\big),
 \qquad
 \sum_{\chi\ne1}|S_\chi|^2=hu-u^2=ur .
$$
Indeed a sum over all characters of an element is $h$ for zero and
zero otherwise. Apply this to $a+b+c-\kappa$ and to $a-b$ with
entries in $B$. Bounding one factor in each cubic term and using
$\sqrt2<99/70$ gives
$$70D(u+r)\ge ur(70u-99d). \tag{2}$$
The finite character identities and complex estimates are mathematical
inputs to the numerical theorem.

## An extra lost ordinary pair on each restored chord

Assume a violation, so the total number $e$ of unordered defective
pairs is at most $n-4$. Let $g$ be the ordered count of defective
pairs internal to $B$. Write $z$ for the number of $x\in B$ with
$\kappa-2x\in B$, and $f$ for the number of flexes there. If $b_0$
counts triples in $B$ alone, $6b_0=u^2-D-3z+2f$. Let $H_2$ count
original exact triples with precisely two members of $B$. We have
$$u(u-1)\le6b_0+2H_2+g.$$
At most $z-f$ of these $H_2$ lines are tangents. Every other one
contains a hole. Denote their number by $q_0$, so
$2q_0\ge D-u+z-g$.

[Add all the holes](augmented.md#an-inequality-on-the-enlarged-real-configuration).
For $u\ge60$ the configuration is noncollinear. Let $T$ count
ordinary lines after addition. At least $q_0$ distinct original
lines now contain at least four points. Melchior gives $3+q_0\le T$.
There are three possible sources of ordinary lines.

* Pairs in the full coset give only tangents, at most $u+r$.
* An original pair with at least one outsider consumes one of the
  $e-g/2$ original defective pairs of this type.
* A hole and an outsider give at most $r\ell-q_0$ ordinary lines.
  Each restored chord consumes a distinct pair of this kind.

It follows that
$$3+q_0\le T\le u+r+e-g/2+r\ell-q_0,$$
and substituting the lower bound on $2q_0$ and $g\le2e$ yields
$$D+z\le4u+2\ell-11+(\ell+1)r. \tag{3}$$

## At most seven holes

Assume $u\ge60$, $1\le\ell$, $u\ge3\ell+16$ and
$$70D\le u(70(u-\ell-8)-99d). \tag{4}$$
Using (4) in (2) gives $D\ge(\ell+8)r$. Now (3) gives
$7r\le4u+2\ell-11$, hence $r\le u-\ell-9$.
By the [complement count](uniform.md#a-direct-injection),
$D\ge r(u-r)$. If $r\ge8$ then
$$
 r(u-r)-(\ell+1)r=(r-8)(u-r-\ell-9)+8(u-\ell-9)>4u+2\ell-11,
$$
contradicting (3). Thus $r\le7$. The
[insertion bound](uniform.md#reinsertion), with all $\ell$ outsiders
charged, now gives
$$
 6(F(n)-t_3)\ge2\ell(u-\ell-39)+6\ell(7-r)+r(u-r-12)-4>0.
$$
This proves the local claim by taking $G=B=A$, since
$D\le\min\{md,m(k+3)+2k-8\}$.

## Removing the maximum-degree assumption

Write $g_x$ for the internal defect degree in $A$ and
$s_t=|\{x\in A:g_x>t\}|$. Suppose $m\ge61$, $m\ge3k+20$, and for
one integer $t\ge0$ we have
$$3(k+1+t)+4s_t<m,\qquad 99(k+1+t)\le70(m-2k-13). \tag{5}$$
Keep $G=\{x\in A:g_x\le t\}$. With $d=k+1+t$ we have
$d_x(G)\le d+s_t$ for $x\in G$, giving a closed coset $P$. Refill
$B=A\cap P$. For $x\in G$, $d_x(B)\le d_x(A)\le d$, since
completions of two members of $B$ stay in $P$. This is why the
Fourier bound pays no $s_t$ in its coefficient.

Let $a=m-u\le s_t$. For each smooth outlier, a partner in $B$
completes outside $P$. At most $a$ such completions are smooth
originals and at most $k$ other partners supply exact triples.
The remaining pairs are defective in both orders. Therefore
$$
 2a(m-2a-k)\le 2(n-4),\qquad
 D+2a(m-2a-k)\le u(k+1)+2(n-4).
$$
Here the second estimate reserves the cross defects before bounding
the internal defects of $B$. Since $3k+4a<m$ and $m\ge3k+20$,
$a\ge2$ would give $a(m-2a-k)\ge2(m-k-4)>n-4$.
Thus $a\le1$, $u=m-a\ge60$, $\ell=k+a$ and $u\ge3\ell+16$.
The second estimate gives $D\le u(k+5-2a)$ by considering $a=0,1$.
This and (5) imply (4), finishing the proof.

A test using only sizes follows. For any integer $p\ge1$ it suffices
that $m\ge61$, $m\ge3k+20$ and
$$
 16(m+k-4)<p\big(2(m-3k)-3(p+1)\big),\qquad
 99(k+p)\le70(m-2k-13).
$$
Indeed $\sum_{t=0}^{p-1}s_t\le\sum_x g_x\le2(n-4)$. If the first
inequality of (5) failed for all $0\le t<p$, summing the failures
would contradict the displayed strict inequality. Finally,
$239k+10200\le70m$ implies either the quarter test or this test at
$p=92$.

[The integer proof](orchard_spectrum.lean) checks (3) from the
counting inequalities, the implications of (2)–(4), the local test,
the outlier and tail calculations and the final linear comparison.
The real cubic group law, character argument, geometric counts and
Melchior application remain outside Lean. This proof does not change
the global entry theorem.
