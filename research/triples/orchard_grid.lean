import triples.orchard_pencil

/- The two cubics used in a nine-point grid can both split into lines.
   No line on one side is allowed to be a component of the other side. -/
namespace OrchardPlane
open Lean.Grind
set_option maxHeartbeats 8000000

variable {K : Type} [Field K]

structure Line (K : Type) where
  a : K
  b : K
  c : K

def Line.val (L : Line K) (x y : K) := L.a*x + L.b*y + L.c
def Line.top (L : Line K) (t : K) := L.a*t + L.b
def Line.valid (L : Line K) := L.a ≠ 0 ∨ L.b ≠ 0

def product (A B C : Line K) : Form K :=
  ⟨A.a*B.a*C.a,
   A.b*B.a*C.a+A.a*B.b*C.a+A.a*B.a*C.b,
   A.a*B.b*C.b+A.b*B.a*C.b+A.b*B.b*C.a,
   A.b*B.b*C.b,
   A.c*B.a*C.a+A.a*B.c*C.a+A.a*B.a*C.c,
   A.a*B.b*C.c+A.a*B.c*C.b+A.b*B.a*C.c+A.b*B.c*C.a+A.c*B.a*C.b+A.c*B.b*C.a,
   A.c*B.b*C.b+A.b*B.c*C.b+A.b*B.b*C.c,
   A.a*B.c*C.c+A.c*B.a*C.c+A.c*B.c*C.a,
   A.b*B.c*C.c+A.c*B.b*C.c+A.c*B.c*C.b,
   A.c*B.c*C.c⟩

theorem product_val (A B C : Line K) (x y : K) :
    (product A B C).value x y = A.val x y * B.val x y * C.val x y := by
  simp only [Form.value,product,Line.val]
  grind

theorem product_top (A B C : Line K) (t : K) :
    (product A B C).top t = A.top t * B.top t * C.top t := by
  simp only [Form.top,product,Line.top]
  grind

variable {A B C L M : Line K} {t : K}

theorem Line.top_nonzero (h : L.valid) : Nonzero L.top := by
  unfold valid at h
  by_cases he : L.b = 0
  · exact ⟨1,by unfold top; grind⟩
  · exact ⟨0,by unfold top; grind⟩

theorem Line.top_poly (L : Line K) : Poly L.top := (linear_poly _ _).poly

theorem product_full (big : Many K) (ha : A.valid) (hb : B.valid) (hc : C.valid) :
    (product A B C).full := by
  have h := Nonzero.mul big A.top_poly B.top_poly
    (Line.top_nonzero ha) (Line.top_nonzero hb)
  obtain ⟨t,ht⟩ := Nonzero.mul big (A.top_poly.mul B.top_poly) C.top_poly h (Line.top_nonzero hc)
  change A.top t * B.top t * C.top t ≠ 0 at ht
  rw [← product_top] at ht
  unfold Form.top at ht
  unfold Form.full
  grind

def Line.root (L : Line K) (t x : K) := (L.top t)⁻¹ * (-(L.a*x + L.c))

theorem Line.root_deg (L : Line K) (t : K) : Deg 1 (L.root t) := by
  rw [show L.root t = (fun x => (L.top t)⁻¹ * ((-L.a)*x + (-L.c))) by
    funext x; unfold root; grind]
  exact (linear_poly _ _).scale _

theorem Line.factor (h : L.top t ≠ 0) (x y : K) :
    L.val (x+t*y) y = L.top t * (y - L.root t x) := by
  have he := Field.mul_inv_cancel h
  unfold root val
  generalize hi : (L.top t)⁻¹ = v at *
  unfold top at he ⊢
  grind

theorem three_factors (ha : A.top t ≠ 0) (hb : B.top t ≠ 0) (hc : C.top t ≠ 0)
    (x y : K) :
    ((product A B C).shear t).value x y =
      (y-A.root t x)*(y-B.root t x)*(y-C.root t x) := by
  have ht : (product A B C).top t ≠ 0 := by rw [product_top]; grind
  have he := shear_eq ht x y
  rw [product_val,Line.factor ha,Line.factor hb,Line.factor hc] at he
  rw [product_top] at he
  grind

theorem extract_three (big : Many K) (a b c u v w : K)
    (h : ∀ y, eval3 a b c y 1 = (y-u)*(y-v)*(y-w)) :
    a = -(u+v+w) ∧ b = u*v+u*w+v*w ∧ c = -(u*v*w) := by
  obtain ⟨hc,h₁⟩ := strip_power big (linear_poly (a+(u+v+w)) (b-(u*v+u*w+v*w))).poly
    (c+u*v*w) (by
      intro y
      have he := h y
      unfold eval3 at he
      grind)
  have h₀ := h₁ 0
  have h₂ := h₁ 1
  grind

theorem split_norm (u v w d e f : K) :
    norm3 (-(u+v+w)) (u*v+u*w+v*w) (-(u*v*w)) d e f =
    ((d*u+e)*u+f)*((d*v+e)*v+f)*((d*w+e)*w+f) := by
  unfold norm3 z0 z1 z2
  grind

theorem norm_values (big : Many K) (P Q : Cubic K) (x u v w : K)
    (h : ∀ y, P.value x y = (y-u)*(y-v)*(y-w)) :
    norm P (difference P Q) x = Q.value x u * Q.value x v * Q.value x w := by
  obtain ⟨a,b,c⟩ := extract_three big _ _ _ u v w h
  have he (y : K) (hz : P.value x y = 0) :
      Q.value x y = red (difference P Q) x y := by rw [red_difference,hz]; grind
  rw [he u (by rw [h]; grind),he v (by rw [h]; grind),he w (by rw [h]; grind)]
  unfold norm
  rw [a,b,c,split_norm]
  rfl

#print axioms product_full
#print axioms norm_values
/-- A single witness on the line outside the other cubic suffices. -/
def escapes (L : Line K) (G : Form K) : Prop :=
  ∃ x y, L.val x y = 0 ∧ G.value x y ≠ 0

variable {G H : Form K}

theorem escape_fibre (h : L.top t ≠ 0) (hg : G.top t ≠ 0) (he : escapes L G) :
    Nonzero (fun x => (G.shear t).value x (L.root t x)) := by
  obtain ⟨x,y,hl,hn⟩ := he
  have hf := Line.factor h (x-t*y) y
  rw [show x-t*y+t*y = x by grind,hl] at hf
  have hy : L.root t (x-t*y) = y := by grind
  refine ⟨x-t*y,?_⟩
  change (G.shear t).value (x-t*y) (L.root t (x-t*y)) ≠ 0
  rw [hy]
  rw [← shear_at hg] at hn
  grind

theorem proper_product (big : Many K) (ha : escapes A G) (hb : escapes B G)
    (hc : escapes C G) : properPair (product A B C) G := by
  intro t ht hg
  rw [product_top] at ht
  have h₁ : A.top t ≠ 0 := by grind
  have h₂ : B.top t ≠ 0 := by grind
  have h₃ : C.top t ≠ 0 := by grind
  have po (L : Line K) := (line_deg _ (shear_valid G t) (L.root_deg t)).poly
  have hab := Nonzero.mul big (po A) (po B) (escape_fibre h₁ hg ha) (escape_fibre h₂ hg hb)
  obtain ⟨x,hx⟩ := Nonzero.mul big ((po A).mul (po B)) (po C) hab (escape_fibre h₃ hg hc)
  exact ⟨x,by rw [norm_values big _ _ x _ _ _ (three_factors h₁ h₂ h₃ x)]; exact hx⟩

/-- Each row needs a point away from the column cubic, to certify
    that a row is not a common line. No distinctness of slopes is needed. -/
theorem split_pencil (big : Many K) (a : A.valid) (b : B.valid) (c : C.valid)
    (hg : G.full) (ha : escapes A G) (hb : escapes B G) (hc : escapes C G)
    (ps : List (Pt K)) (hn : ps.Nodup) (h8 : 8 ≤ ps.length)
    (hon : ∀ p ∈ ps, (product A B C).value p.1 p.2 = 0 ∧
      G.value p.1 p.2 = 0 ∧ H.value p.1 p.2 = 0) :
    inPencil (product A B C) G H :=
  proper_pencil big (product_full big a b c) hg (proper_product big ha hb hc) ps hn h8 hon

def onThree (A B C : Line K) (p : Pt K) :=
  A.val p.1 p.2 = 0 ∨ B.val p.1 p.2 = 0 ∨ C.val p.1 p.2 = 0

theorem onThree.zero {p : Pt K} (h : onThree A B C p) :
    (product A B C).value p.1 p.2 = 0 := by
  rw [product_val]
  unfold onThree at h
  grind

variable {U V W : Line K}

theorem grid_eight (big : Many K) (a : A.valid) (b : B.valid) (c : C.valid)
    (u : U.valid) (v : V.valid) (w : W.valid)
    (ha : escapes A (product U V W)) (hb : escapes B (product U V W))
    (hc : escapes C (product U V W))
    (ps : List (Pt K)) (hn : ps.Nodup) (h8 : 8 ≤ ps.length)
    (hon : ∀ p ∈ ps, onThree A B C p ∧ onThree U V W p ∧ H.value p.1 p.2 = 0)
    {q : Pt K} (h₁ : onThree A B C q) (h₂ : onThree U V W q) :
    H.value q.1 q.2 = 0 := by
  have hp : inPencil (product A B C) (product U V W) H := by
    apply split_pencil big a b c (product_full big u v w) ha hb hc ps hn h8
    intro p h
    obtain ⟨r,s,g⟩ := hon p h
    exact ⟨r.zero,s.zero,g⟩
  exact hp.contains h₁.zero h₂.zero

#print axioms proper_product
#print axioms split_pencil
#print axioms grid_eight

end OrchardPlane
