import triples.orchard_nine_bound
import triples.orchard_poly_arith

/- A rational root of a monic cubic of total degree three forces a line.
   The proof descends on the denominator using Euclidean division. -/
namespace OrchardPlane
open Lean.Grind
set_option maxHeartbeats 5000000

variable {K : Type} [Field K]
variable {P : Cubic K} {u v : K → K} {m : Nat}

def Cubic.noLine (P : Cubic K) : Prop :=
  ∀ a b : K, ∃ x, P.value x (a*x+b) ≠ 0

def solves (P : Cubic K) (u v : K → K) : Prop :=
  ∀ x, eval3 (P.a x) (P.b x) (P.c x) (u x) (v x) = 0

theorem eval_poly (hp : P.valid) (hu : Poly u) (hv : Poly v) :
    Poly (fun x => eval3 (P.a x) (P.b x) (P.c x) (u x) (v x)) := by
  obtain ⟨a,b,c⟩ := hp
  exact (((((hu.add (a.poly.mul hv)).mul hu).add
      ((b.poly.mul hv).mul hv)).mul hu).add (((c.poly.mul hv).mul hv).mul hv))

theorem transport_root (big : Many K) (hp : P.valid)
    (hv : Poly v) (hn : ∃ x, v x ≠ 0) (h : solves P u v)
    {s t : K → K} (hs : Poly s) (ht : Poly t)
    (he : ∀ x, u x * t x = v x * s x) : solves P s t := by
  obtain ⟨a,ha⟩ := hn
  have hn' : ∃ x, v x * v x * v x ≠ 0 := ⟨a,by grind⟩
  apply Poly.cancel big ((hv.mul hv).mul hv) (eval_poly hp hs ht) hn'
  intro x
  have hh := h x
  have := he x
  unfold eval3 at hh ⊢
  grind

theorem polynomial_line (big : Many K) (hp : P.valid) (hu : Poly u)
    (h : solves P u (fun _ => 1)) : ∃ a b, ∀ x, P.value x (a*x+b) = 0 := by
  have hdeg : Deg 1 u := by
    rcases exact_or_zero hu with hz | ⟨n,hx⟩
    · rw [show u = (fun _ => 0) from funext hz]
      exact Deg.const _ _
    by_cases hle : n ≤ 1
    · exact hx.1.weaken hle
    have hs : n+n+n = (n+n+n-1)+1 := by omega
    have hh := Exact.mul big (Exact.mul big hx hx) hx
    have h₁ := (hp.1.mul hx.1).mul hx.1
    have h₂ := hp.2.1.mul hx.1
    have hb : Deg (n+n+n-1) (fun x =>
        ((0:K) - P.a x*u x*u x) - P.b x*u x - P.c x) :=
      (((Deg.const _ _).sub (h₁.weaken (by omega))).sub (h₂.weaken (by omega))).sub
        (hp.2.2.weaken (by omega))
    have eq : (fun x => u x*u x*u x) =
        (fun x => ((0:K) - P.a x*u x*u x) - P.b x*u x - P.c x) := by
      funext x
      have := h x
      unfold eval3 at this
      grind
    exfalso
    apply hh.2
    rw [hs,eq]
    exact hb
  obtain ⟨d,hd,he⟩ := hdeg 0
  refine ⟨d 0,u 0,?_⟩
  intro x
  have eq : d 0 * x + u 0 = u x := by
    have := he x
    have := hd x 0
    grind
  rw [eq]
  exact h x

/-- A shortest denominator divides every b for which u*b is a multiple
    of it. Otherwise the nonzero remainder supplies a shorter one. -/
theorem shortest (big : Many K) (hp : P.valid) (hu : Poly u) (hv : Exact m v)
    (hn : ∃ x, v x ≠ 0) (h : solves P u v)
    (minimal : ∀ s t, Poly s → Below m t → solves P s t → ∀ x, t x = 0)
    {b w : K → K} (hb : Poly b) (hw : Poly w)
    (he : ∀ x, u x * b x = v x * w x) :
    ∃ q, Poly q ∧ ∀ x, b x = q x * v x := by
  obtain ⟨q,hq,hr⟩ := divide hb hv
  have hz := minimal _ _ (hw.sub (hq.mul hu)) hr
    (transport_root big hp hv.1.poly hn h (hw.sub (hq.mul hu)) hr.deg.poly (by
      intro x
      have := he x
      grind))
  exact ⟨q,hq,fun x => by have := hz x; grind⟩

theorem no_fraction (big : Many K) (hp : P.valid) (hl : P.noLine)
    (hu : Poly u) (hv : Deg m v) (h : solves P u v) : ∀ x, v x = 0 := by
  induction m using Nat.strongRecOn generalizing u v with
  | ind m ih =>
    have smaller : ∀ s t, Poly s → Below m t → solves P s t → ∀ x, t x = 0 := by
      intro s t hs ht ht'
      cases m with
      | zero => exact ht
      | succ m => exact ih m (by omega) hs ht ht'
    by_cases hs : Below m v
    · exact smaller u v hu hs h
    have hv' : Exact m v := ⟨hv,hs⟩
    intro x
    apply Classical.byContradiction
    intro hx
    have hn : ∃ t, v t ≠ 0 := ⟨x,hx⟩
    -- v divides u^3. Descent gives v | u^2, then v | u.
    have pw := ((((Deg.const 0 (0:K)).poly.sub ((hp.1.poly.mul hu).mul hu)).sub
        ((hp.2.1.poly.mul hu).mul hv.poly)).sub ((hp.2.2.poly.mul hv.poly).mul hv.poly))
    obtain ⟨q,hq,hq'⟩ := shortest big hp hu hv' hn h smaller (hu.mul hu) pw (by
      intro z
      have := h z
      unfold eval3 at this
      grind)
    obtain ⟨r,hr,hr'⟩ := shortest big hp hu hv' hn h smaller hu hq (by
      intro z
      have := hq' z
      grind)
    have root : solves P r (fun _ => 1) :=
      transport_root big hp hv.poly hn h hr (Deg.const 0 1).poly (by
        intro z
        have := hr' z
        grind)
    obtain ⟨a,b,hab⟩ := polynomial_line big hp hr root
    obtain ⟨t,ht⟩ := hl a b
    exact ht (hab t)

theorem no_root_of_no_line (big : Many K) (hp : P.valid) (hl : P.noLine) :
    P.noRoot := fun _ _ hu hv h => no_fraction big hp hl hu.poly hv h

theorem nine_of_no_line (big : Many K) {Q : Cubic K} (hp : P.valid) (hl : P.noLine)
    (hq : Q.valid) (hne : P ≠ Q)
    (xs : List K) (hx : xs.Nodup)
    (hon : ∀ x ∈ xs, ∃ y, P.value x y = 0 ∧ Q.value x y = 0) :
    xs.length ≤ 9 :=
  nine hp (no_root_of_no_line big hp hl) hq hne xs hx hon

#print axioms polynomial_line
#print axioms no_fraction
#print axioms nine_of_no_line
end OrchardPlane
