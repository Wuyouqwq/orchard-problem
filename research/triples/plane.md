# Affine cubics and the incidence certificate

[Rows.ordered_certificate](orchard_plane_matrix.lean) constructs the existing weighted incidence certificate directly from cubic data over an ordered field. The input no longer contains the pair bound. The project still needs a geometric construction of the rows, their sizes, and the local charging estimates to use the numerical descent for real configurations.

## Scope

* [affine_nine](orchard_shear.lean) bounds any list of distinct common affine points of two nonproportional degree-three equations by nine. The first equation must contain no affine line over the field. The second may be reducible.
* [affine_eight](orchard_eight.lean) forces a third degree-three equation through a ninth common point if it passes through the other eight. Neither an interpolation hypothesis nor generic coordinates are input.
* [Rows.inter](orchard_plane_matrix.lean) allows the marked points to be a subset of the zeros on each cubic. The labels are distinct, the listed point coordinates are distinct, and marks are binary. Each row has the stated size, lies on a full cubic containing no line, and the equations are pairwise nonproportional. The certificate also requires sizes greater than nine and at most $n$ columns.
* [Rows.ninth](orchard_plane_matrix.lean) concludes geometric membership even for partial rows. [Rows.closed](orchard_plane_matrix.lean) concludes a mark given completeness of the third row. [Rows.smooth_closed](orchard_smooth.lean) needs only the smooth zeros to be marked. A partially recorded row can still omit a smooth point by choice.

The field interface is Lean's `Lean.Grind.Field`. The proofs use `Many`, the existence of arbitrarily long lists of distinct elements avoiding any prescribed element. [many_ordered](orchard_plane_matrix.lean) supplies this from the ordered field axioms. There is no dependency on Mathlib or a real-to-complex embedding.

## Elimination in total degree

The [univariate library](orchard_polyline.lean) represents polynomial functions of degree at most $n+1$ by division of $f(x)-f(t)$ by $x-t$ with quotient of degree at most $n$ for every $t$. [Leading terms and division](orchard_poly_arith.lean) give cancellation and polynomial division over the infinite field.

[Choose a shear](orchard_shear.lean) $X=x-ty$ avoiding all collisions of the finitely many points and the zeros of the leading forms at $(t,1)$. The product of the polynomials to be avoided is nonzero. After dividing by the leading constants, write

$$
P=y^3+a y^2+b y+c,\qquad D=Q-P=d y^2+e y+f.
$$

The degrees in $X$ of the two coefficient triples are bounded by $(1,2,3)$. Multiplication by $D$ modulo $P$ in the basis $1,y,y^2$ has columns

$$
u=(f,e,d),\quad v=(-cd,f-bd,e-ad),\quad
w=(-c(e-ad),-cd-b(e-ad),f-bd-a(e-ad)).
$$

In [the norm calculation](orchard_nine_bound.lean), $z=u\times v$ has degree bounds $(4,5,6)$, so $N=z\cdot w$ has degree at most **nine**. Every common point projects to a zero of $N$. To show $N$ is nonzero, write $P^*(r,s)=r^3+ar^2s+brs^2+cs^3$. Direct identities give

$$
P^*(z_1,z_0)=(dz_1-(e-ad)z_0)N,\qquad
P^*(e-ad,d)=(e-ad)z_0-dz_1.
$$

If $N$ vanished identically, absence of a rational root would force $z_0=0$, then $z_1=0$, then $d=0$. Now $z_0=e^2$ and $N=f^3$, contradicting distinctness.

[The rational root argument](orchard_cubic_line.lean) only assumes absence of lines. Take a solution $P^*(r,s)=0$ with nonzero denominator of least degree. If $s$ divides $rb$, division of $b$ by $s$ shows that the remainder would give a smaller denominator unless it is zero. Applying this repeatedly to $s\mid r^3$ gives $s\mid r$. The resulting polynomial root has degree at most one since its cube would otherwise dominate the remaining terms. This gives a line.

## Why a ninth point is forced

With $R$ the reduced third equation, [check7](orchard_eight.lean) is $z\cdot (R_c,R_b,R_a)$ of degree at most seven. At a common point of $P,Q$, the vector $z$ equals $z_0(1,y,y^2)$. Eight common points of all three equations make this polynomial vanish identically. If $z_0$ vanished at the ninth, all three cofactors would vanish there. In that fibre $w-\lambda v=0$ for some scalar $\lambda$, including the case of a zero first column. Consequently $N=z\cdot(w-\lambda v)$ has a double root. A nonzero polynomial of degree at most nine with nine distinct roots cannot have one of them double.

## A pencil with only eight given points

The stronger [affine_pencil](orchard_pencil.lean) takes any third form $H$ of degree at most three, including lower degrees. After the shear, subtract its leading vertical term times $P$ and denote the remainder column by $r$. Both $\det(u,yu,r)$ and $\det(r,yr,u)$ have degree at most seven, using multiplication modulo $P$. Both vanish on the eight given fibres, hence identically.

Whenever $N\ne0$, the first determinant puts $r=s u+t v$. The second then gives $t^2N=0$. Fix one such fibre $X_0$ and take its scalar $s_0$. The norm of $r-s_0u$ has the eight original roots and also a double root at $X_0$, since the entire column vanishes there. It vanishes identically. On all good fibres this norm equals $(s-s_0)^3N$, so $r=s_0u$ there. The polynomial identity follows over the infinite field. Undoing the shear gives $H\in\langle F,G\rangle$. No ninth point is assumed.

[grid_eight](orchard_grid.lean) applies the same argument when both equations are products of three lines. Every row line must have a point off the union of the column lines. This supplies a nonzero norm by evaluation along the three factors. Eight distinct common points on a third cubic force every other common point onto it. The affine grid lemma does not construct the required arrangement or prove that the rows in an individual application have no common factor.

## Smooth rows

[affine_smooth](orchard_smooth.lean) rules out a singularity of the first cubic among nine distinct intersections. Translate the fibre so its point is at $y=0$. At a singular point the constant term of the translated $P$ vanishes twice in $X$, the linear coefficient vanishes and the constant term of the difference vanishes. In the norm expansion each term then vanishes at least twice. This contradicts the degree-nine bound. Thus if two rows share another marked point beyond the eight common to a third row, the pencil first puts it on the third cubic. Taking that cubic as the first equation now proves smoothness, which suffices to infer its mark. The eight-point pencil and smooth-row statements have separate hypotheses.

## Exact tests

[check_plane.py](check_plane.py) uses the graph $y=x^3$ at $x=1,2,\ldots,8,-36$. The exponents of cubic monomials on this graph include $0,1,\ldots,7,9$. The monic polynomial with those nine roots has zero coefficient at degree eight, so it lifts to a cubic. The nine evaluations have rank eight and deleting any one retains rank eight. Replacing the last pair by $9,-37$ gives another cubic through just seven of the nine points. Thus neither numerical bound can be improved in this setting. The check also computes the norm and the degree-seven determinant with exact fractions.

The same script tests two products of lines $x^3-x,y^3-4y$ and a cusp. On $(t^2,t^3)$ the polynomial $t^2\prod_{r=1}^7(t-r)$ lifts to a cubic because it has no linear term. Its intersection with $y^2=x^3$ has exactly eight distinct affine points and the origin is singular on the cusp. Thus the eight-point theorem alone cannot promise a ninth distinct affine point or smoothness of the eight.

From the research directory, with Lean 4.36.0 and Python 3, run

```sh
python -B triples/verify_plane.py
```

Use `--lean PATH` for a specific executable and `--build-dir NEW_DIRECTORY` to keep the output modules. The verifier rebuilds all dependencies of this result in an empty directory, checks the printed axioms and runs the examples. The numerical threshold proof is a separate target.

## Method references

The [line restriction and resultant bounds in the Ramsey project](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Combinatorics/SharpRamsey/Geometry/ScaledTangentDot.lean#L105-L131) suggested separating projection from elimination. The [bidegree bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Combinatorics/SharpRamsey/Geometry/ScaledTangentDot.lean#L257-L278) with both separate degrees equal to three gives eighteen. Tracking total degree in the explicit norm gives nine. [Filtered plane estimates](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Algebra/Determinantal/FilteredPlane.lean#L183-L201) provide another route via Hilbert functions. The proofs here are independent and import neither project.
