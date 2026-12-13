import triples.orchard_cubic_line

/- A separating projection preserving both top degrees.
   The input points do not have to be in generic position. -/
namespace OrchardPlane
open Lean.Grind
set_option maxHeartbeats 6000000

variable {K : Type} [Field K] {f g : K → K}

def Nonzero (f : K → K) := ∃ t, f t ≠ 0

theorem Nonzero.mul (big : Many K) (hf : Poly f) (hg : Poly g)
    (h : Nonzero f) (k : Nonzero g) : Nonzero (fun t => f t*g t) := by
  apply Classical.byContradiction
  intro h₀
  obtain ⟨t,ht⟩ := k
  exact ht (Poly.cancel big hf hg h (fun x => Classical.byContradiction
    (fun hx => h₀ ⟨x,hx⟩)) t)

abbrev Pt (K : Type) := K × K

def project (t : K) (p : Pt K) := p.1 - t*p.2

theorem linear_poly (a b : K) : Deg 1 (fun x => a*x+b) :=
  (Deg.coord.scale a).add (Deg.const 1 b)

theorem quadratic_poly (a b c : K) : Deg 2 (fun x => (a*x+b)*x+c) :=
  ((linear_poly a b).mul Deg.coord).add (Deg.const 2 c)

theorem cubic_poly (a b c d : K) : Deg 3 (fun x => ((a*x+b)*x+c)*x+d) :=
  ((quadratic_poly a b c).mul Deg.coord).add (Deg.const 3 d)

theorem project_poly (p : Pt K) : Poly (fun t => project t p) :=
  ((Deg.const 1 p.1).sub (Deg.coord.mul (Deg.const 0 p.2))).poly

def separate (p : Pt K) : List (Pt K) → K → K
  | [], _ => 1
  | q::qs, t => (project t p - project t q)*separate p qs t

def distinct : List (Pt K) → K → K
  | [], _ => 1
  | p::ps, t => separate p ps t * distinct ps t

theorem different {p q : Pt K} (h : p ≠ q) :
    Nonzero (fun t => project t p - project t q) := by
  by_cases he : p.1 = q.1
  · have hn : p.2 ≠ q.2 := fun hh => h (Prod.ext he hh)
    exact ⟨1, by unfold project; grind⟩
  · exact ⟨0, by unfold project; grind⟩

theorem separate_poly (big : Many K) (p : Pt K) (ps : List (Pt K))
    (hn : p ∉ ps) : Poly (separate p ps) ∧ Nonzero (separate p ps) := by
  induction ps with
  | nil =>
    exact ⟨(Deg.const 0 1).poly,0,by simp only [separate]; grind⟩
  | cons q qs ih =>
    have hne : p ≠ q := by intro h; exact hn (by simp [h])
    obtain ⟨hp,hq⟩ := ih (by intro h; exact hn (by simp [h]))
    have h := (project_poly p).sub (project_poly q)
    exact ⟨h.mul hp, Nonzero.mul big h hp (different hne) hq⟩

theorem distinct_poly (big : Many K) (ps : List (Pt K)) (hn : ps.Nodup) :
    Poly (distinct ps) ∧ Nonzero (distinct ps) := by
  induction ps with
  | nil =>
    exact ⟨(Deg.const 0 1).poly,0,by simp only [distinct]; grind⟩
  | cons p ps ih =>
    obtain ⟨h₀,h₁⟩ := List.nodup_cons.mp hn
    obtain ⟨hp,hq⟩ := ih h₁
    obtain ⟨ha,hb⟩ := separate_poly big p ps h₀
    exact ⟨ha.mul hp, Nonzero.mul big ha hp hb hq⟩

theorem separate_ok {t : K} {p : Pt K} {ps : List (Pt K)} (h : separate p ps t ≠ 0) :
    project t p ∉ ps.map (project t) := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    rw [separate] at h
    have hn : project t p ≠ project t q := by grind
    have h' := ih (by grind)
    simp [hn,h']

theorem distinct_ok {t : K} {ps : List (Pt K)} (h : distinct ps t ≠ 0) :
    (ps.map (project t)).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [distinct] at h
    rw [List.map_cons, List.nodup_cons]
    exact ⟨separate_ok (by grind),ih (by grind)⟩

/-- Coefficients of the terms x^i y^j of total degree at most three. -/
structure Form (K : Type) where
  c30 : K
  c21 : K
  c12 : K
  c03 : K
  c20 : K
  c11 : K
  c02 : K
  c10 : K
  c01 : K
  c00 : K

def Form.value (F : Form K) (x y : K) : K :=
  ((F.c30*x + F.c20)*x + F.c10)*x + F.c00 +
  ((F.c21*x + F.c11)*x + F.c01)*y + (F.c12*x+F.c02)*y*y + F.c03*y*y*y

def Form.top (F : Form K) (t : K) := ((F.c30*t+F.c21)*t+F.c12)*t+F.c03

def Form.full (F : Form K) : Prop :=
  F.c30 ≠ 0 ∨ F.c21 ≠ 0 ∨ F.c12 ≠ 0 ∨ F.c03 ≠ 0

def Form.noLine (F : Form K) : Prop :=
  ∀ x y a b, a ≠ 0 ∨ b ≠ 0 → ∃ s : K, F.value (x+a*s) (y+b*s) ≠ 0

def differentForms (F G : Form K) : Prop :=
  ∀ a b : K, a ≠ 0 → b ≠ 0 → ∃ x y, a*F.value x y ≠ b*G.value x y

variable {F G : Form K}

theorem top_poly (F : Form K) : Poly F.top := (cubic_poly _ _ _ _).poly

theorem strip_power (big : Many K) (hf : Poly f) (c : K)
    (h : ∀ x, f x * x + c = 0) : c = 0 ∧ ∀ x, f x = 0 := by
  have hc : c = 0 := by have := h 0; grind
  exact ⟨hc,unique_off big hf 0 (fun x hne => by have := h x; grind)⟩

theorem top_nonzero (big : Many K) (h : F.full) : Nonzero F.top := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨hd,h₂⟩ := strip_power big (quadratic_poly F.c30 F.c21 F.c12).poly F.c03
    (fun x => Classical.byContradiction (fun hx => hn ⟨x,hx⟩))
  obtain ⟨hc,h₁⟩ := strip_power big (linear_poly F.c30 F.c21).poly F.c12 h₂
  obtain ⟨hb,h₀⟩ := strip_power big (Deg.const 0 F.c30).poly F.c21 h₁
  have := h₀ 0
  unfold Form.full at h
  grind

theorem choose_shear (big : Many K) (hf : F.full) (hg : G.full)
    {ps : List (Pt K)} (hn : ps.Nodup) :
    ∃ t, F.top t ≠ 0 ∧ G.top t ≠ 0 ∧ (ps.map (project t)).Nodup := by
  have h := Nonzero.mul big (top_poly F) (top_poly G)
    (top_nonzero big hf) (top_nonzero big hg)
  obtain ⟨hp,hq⟩ := distinct_poly big ps hn
  obtain ⟨t,ht⟩ := Nonzero.mul big ((top_poly F).mul (top_poly G)) hp h hq
  exact ⟨t,by grind,by grind,distinct_ok (by grind)⟩

def Form.shear (F : Form K) (t : K) : Cubic K :=
  ⟨fun x => (F.top t)⁻¹ * ((3*F.c30*t*t+2*F.c21*t+F.c12)*x +
      (F.c20*t*t+F.c11*t+F.c02)),
   fun x => (F.top t)⁻¹ * (((3*F.c30*t+F.c21)*x+(2*F.c20*t+F.c11))*x +
      (F.c10*t+F.c01)),
   fun x => (F.top t)⁻¹ * (((F.c30*x+F.c20)*x+F.c10)*x+F.c00)⟩

theorem shear_valid (F : Form K) (t : K) : (F.shear t).valid :=
  ⟨(linear_poly _ _).scale _, (quadratic_poly _ _ _).scale _,
      (cubic_poly _ _ _ _).scale _⟩

theorem shear_eq {t : K} (ht : F.top t ≠ 0) (x y : K) :
    F.top t * (F.shear t).value x y = F.value (x+t*y) y := by
  have hi := Field.mul_inv_cancel ht
  unfold Cubic.value eval3 Form.shear Form.value
  dsimp only
  generalize hv : (F.top t)⁻¹ = v at *
  unfold Form.top at hi ⊢
  grind

theorem shear_at {t : K} (ht : F.top t ≠ 0) (x y : K) :
    F.top t * (F.shear t).value (x-t*y) y = F.value x y := by
  rw [shear_eq ht]
  rw [show x-t*y+t*y = x by grind]

theorem shear_noLine {t : K} (ht : F.top t ≠ 0) (hl : F.noLine) :
    (F.shear t).noLine := by
  intro a b
  have hn : 1+t*a ≠ 0 ∨ a ≠ 0 := by grind
  obtain ⟨s,hs⟩ := hl (t*b) b (1+t*a) a hn
  refine ⟨s,?_⟩
  intro h
  apply hs
  rw [show t*b + (1+t*a)*s = s + t*(a*s+b) by grind,
      show b+a*s = a*s+b by grind, ← shear_eq ht, h]
  grind

theorem shear_ne {t : K} (ht : F.top t ≠ 0) (ht' : G.top t ≠ 0)
    (hn : differentForms F G) : F.shear t ≠ G.shear t := by
  intro eq
  obtain ⟨x,y,hxy⟩ := hn _ _ ht' ht
  apply hxy
  rw [← shear_at ht, ← shear_at ht', eq]
  grind

/-- Affine Bézout for two nonproportional cubics, the first with no
    affine line. No separation condition on the coordinates is assumed. -/
theorem affine_nine (big : Many K) (hf : F.full) (hl : F.noLine) (hg : G.full)
    (hfg : differentForms F G) (ps : List (Pt K)) (hn : ps.Nodup)
    (hon : ∀ p ∈ ps, F.value p.1 p.2 = 0 ∧ G.value p.1 p.2 = 0) :
    ps.length ≤ 9 := by
  obtain ⟨t,h₁,h₂,h₃⟩ := choose_shear big hf hg hn
  rw [← List.length_map (f := project t)]
  apply nine_of_no_line big (shear_valid F t) (shear_noLine h₁ hl) (shear_valid G t)
    (shear_ne h₁ h₂ hfg) _ h₃
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨h₄,h₅⟩ := hon p hp
  refine ⟨p.2,?_⟩
  unfold project
  rw [← shear_at h₁] at h₄
  rw [← shear_at h₂] at h₅
  grind

#print axioms choose_shear
#print axioms shear_eq
#print axioms affine_nine

end OrchardPlane
