import triples.orchard_polyline

/- Explicit cubic norm, with the degree of each coefficient accounted for.
   No resultant library and no complex embedding. -/
namespace OrchardPlane
open Lean.Grind
set_option maxHeartbeats 5000000

variable {K : Type} [Field K]

/-- y^3 + a y^2 + b y + c, evaluated homogeneously at y = u/v. -/
def eval3 (a b c u v : K) : K := ((u + a*v)*u + b*v*v)*u + c*v*v*v

/-- Coefficients of the cross product of g and yg modulo the cubic,
    in the basis 1,y,y^2 with g=f+ey+dy^2. -/
def z0 (a b d e f : K) := e*(e-a*d) - d*(f-b*d)
def z1 (a c d e f : K) := a*d*f - e*f - c*d*d
def z2 (b c d e f : K) := f*(f-b*d) + e*c*d

def norm3 (a b c d e f : K) : K :=
  z2 b c d e f * (f-b*d-a*(e-a*d)) -
  z1 a c d e f * (c*d+b*(e-a*d)) -
  z0 a b d e f * (c*(e-a*d))

/-- Two short identities cover both possible ranks of the first two
    columns. They hold before any division, including vanishing pivots. -/
theorem first_identity (a b c d e f : K) :
    eval3 a b c (z1 a c d e f) (z0 a b d e f) =
    (d*z1 a c d e f - (e-a*d)*z0 a b d e f) * norm3 a b c d e f := by
  unfold eval3 norm3 z0 z1 z2
  grind

theorem second_identity (a b c d e f : K) :
    eval3 a b c (e-a*d) d =
    (e-a*d)*z0 a b d e f - d*z1 a c d e f := by
  unfold eval3 z0 z1
  grind

theorem common_zero (a b c d e f y : K)
    (h : eval3 a b c y 1 = 0) (k : (d*y+e)*y+f = 0) :
    norm3 a b c d e f = 0 := by
  unfold eval3 at h
  have hc : c = -((y+a)*y+b)*y := by grind
  have hf : f = -(d*y+e)*y := by grind
  rw [hc, hf]
  unfold norm3 z0 z1 z2
  grind

structure Cubic (K : Type) where
  a : K → K
  b : K → K
  c : K → K

def Cubic.valid (P : Cubic K) : Prop := Deg 1 P.a ∧ Deg 2 P.b ∧ Deg 3 P.c

def Cubic.value (P : Cubic K) (x y : K) := eval3 (P.a x) (P.b x) (P.c x) y 1

/-- A necessary condition for irreducibility over K(X), stated only for
    the two low-degree polynomial-function witnesses used below. -/
def Cubic.noRoot (P : Cubic K) : Prop :=
  ∀ u v : K → K, Deg 5 u → Deg 4 v →
    (∀ x, eval3 (P.a x) (P.b x) (P.c x) (u x) (v x) = 0) → ∀ x, v x = 0

def norm (P D : Cubic K) (x : K) :=
  norm3 (P.a x) (P.b x) (P.c x) (D.a x) (D.b x) (D.c x)

variable {P D : Cubic K}

theorem minors (hp : P.valid) (hd : D.valid) :
    Deg 4 (fun x => z0 (P.a x) (P.b x) (D.a x) (D.b x) (D.c x)) ∧
    Deg 5 (fun x => z1 (P.a x) (P.c x) (D.a x) (D.b x) (D.c x)) ∧
    Deg 6 (fun x => z2 (P.b x) (P.c x) (D.a x) (D.b x) (D.c x)) := by
  obtain ⟨ha,hb,hc⟩ := hp
  obtain ⟨hd,he,hf⟩ := hd
  exact ⟨(he.mul (he.sub (ha.mul hd))).sub (hd.mul (hf.sub (hb.mul hd))),
    (((ha.mul hd).mul hf).sub (he.mul hf)).sub ((hc.mul hd).mul hd),
    (hf.mul (hf.sub (hb.mul hd))).add ((he.mul hc).mul hd)⟩

theorem norm_deg (hp : P.valid) (hd : D.valid) : Deg 9 (norm P D) := by
  obtain ⟨h₀,h₁,h₂⟩ := minors hp hd
  obtain ⟨ha,hb,hc⟩ := hp
  obtain ⟨hd,he,hf⟩ := hd
  have hv := he.sub (ha.mul hd)
  exact ((h₂.mul ((hf.sub (hb.mul hd)).sub (ha.mul hv))).sub
    (h₁.mul ((hc.mul hd).add (hb.mul hv)))).sub (h₀.mul (hc.mul hv))

/-- A nonzero reduced second polynomial gives a nonzero eliminant. -/
theorem norm_nonzero (hp : P.valid) (hd : D.valid) (hi : P.noRoot)
    (hn : ∃ x, D.a x ≠ 0 ∨ D.b x ≠ 0 ∨ D.c x ≠ 0) :
    ∃ x, norm P D x ≠ 0 := by
  apply Classical.byContradiction
  intro h
  have hz (x : K) : norm P D x = 0 := Classical.byContradiction (fun hx => h ⟨x,hx⟩)
  obtain ⟨h₀,h₁,_⟩ := minors hp hd
  have hm := hi _ _ h₁ h₀ (fun x => by
    rw [first_identity]
    have hx := hz x
    unfold norm at hx
    rw [hx]
    grind)
  have hl (x : K) : z1 (P.a x) (P.c x) (D.a x) (D.b x) (D.c x) = 0 := by
    have hv := first_identity (P.a x) (P.b x) (P.c x) (D.a x) (D.b x) (D.c x)
    have hx := hz x
    unfold norm at hx
    rw [hm x, hx] at hv
    unfold eval3 at hv
    grind
  have hv := hd.2.1.sub (hp.1.mul hd.1)
  have hzero := hi _ _ (hv.weaken (m:=5) (by decide)) (hd.1.weaken (m:=4) (by decide))
    (fun x => by
      rw [second_identity (f := D.c x), hm x, hl x]
      grind)
  obtain ⟨x,hx⟩ := hn
  have hb := hm x
  have hr := hz x
  have ha := hzero x
  unfold z0 at hb
  unfold norm norm3 z0 z1 z2 at hr
  have he : D.b x = 0 := by grind
  rw [ha,he] at hr
  grind

def difference (P Q : Cubic K) : Cubic K :=
  ⟨fun x => Q.a x - P.a x, fun x => Q.b x - P.b x, fun x => Q.c x - P.c x⟩

theorem difference_valid {Q : Cubic K} (hp : P.valid) (hq : Q.valid) :
    (difference P Q).valid :=
  ⟨hq.1.sub hp.1, hq.2.1.sub hp.2.1, hq.2.2.sub hp.2.2⟩

theorem difference_ne {Q : Cubic K} (hne : P ≠ Q) :
    ∃ x, (difference P Q).a x ≠ 0 ∨ (difference P Q).b x ≠ 0 ∨
      (difference P Q).c x ≠ 0 := by
  apply Classical.byContradiction
  intro h
  have eq (x : K) : P.a x = Q.a x ∧ P.b x = Q.b x ∧ P.c x = Q.c x := by
    have hn : ¬ (Q.a x - P.a x ≠ 0 ∨ Q.b x - P.b x ≠ 0 ∨ Q.c x - P.c x ≠ 0) :=
      fun hh => h ⟨x,hh⟩
    grind
  apply hne
  have ha := funext (fun x => (eq x).1)
  have hb := funext (fun x => (eq x).2.1)
  have hc := funext (fun x => (eq x).2.2)
  cases P
  cases Q
  simp_all

theorem norm_vanish {Q : Cubic K} {x y : K} (hp : P.value x y = 0)
    (hq : Q.value x y = 0) : norm P (difference P Q) x = 0 := by
  apply common_zero _ _ _ _ _ _ y hp
  simp only [difference]
  unfold Cubic.value eval3 at hp hq
  grind

/-- The x coordinates of the supplied common points are distinct.
    The second cubic is allowed to be reducible. -/
theorem nine {Q : Cubic K} (hp : P.valid) (hi : P.noRoot)
    (hq : Q.valid) (hne : P ≠ Q)
    (xs : List K) (hx : xs.Nodup)
    (hon : ∀ x ∈ xs, ∃ y, P.value x y = 0 ∧ Q.value x y = 0) :
    xs.length ≤ 9 := by
  have hd := difference_valid hp hq
  apply (norm_deg hp hd).root_count xs hx _ (norm_nonzero hp hd hi (difference_ne hne))
  intro x h
  obtain ⟨y,h₁,h₂⟩ := hon x h
  exact norm_vanish h₁ h₂

theorem line_deg (P : Cubic K) (hp : P.valid) {r : K → K} (hr : Deg 1 r) :
    Deg 3 (fun x => P.value x (r x)) := by
  have hf : Deg 3 (fun x => ((r x + P.a x)*r x+P.b x)*r x + P.c x) :=
    ((((hr.add hp.1).mul hr).add hp.2.1).mul hr).add hp.2.2
  have he : (fun x => P.value x (r x)) =
      (fun x => ((r x + P.a x)*r x+P.b x)*r x + P.c x) := by
    funext x
    unfold Cubic.value eval3
    grind
  rw [he]
  exact hf

theorem four_force_line (hp : P.valid) {r : K → K} (hr : Deg 1 r)
    (xs : List K) (hx : xs.Nodup) (h : ∀ x ∈ xs, P.value x (r x) = 0)
    (hs : 4 ≤ xs.length) : ∀ x, P.value x (r x) = 0 :=
  (line_deg P hp hr).many xs hx h hs

#print axioms first_identity
#print axioms norm_deg
#print axioms norm_nonzero
#print axioms nine
#print axioms four_force_line

end OrchardPlane
