import triples.orchard_eight

/- Eight distinct base points force membership in the cubic pencil,
   without requiring a ninth point. Work first in each good fibre. -/
namespace OrchardPlane
open Lean.Grind
set_option maxHeartbeats 6000000

variable {K : Type} [Field K]

structure Col (K : Type) where
  x : K
  y : K
  z : K

def det (u v w : Col K) : K :=
  (u.y*v.z-u.z*v.y)*w.x + (u.z*v.x-u.x*v.z)*w.y + (u.x*v.y-u.y*v.x)*w.z

def comb (a b : K) (u v : Col K) : Col K :=
  ⟨a*u.x+b*v.x, a*u.y+b*v.y, a*u.z+b*v.z⟩

def step (a b c : K) (u : Col K) : Col K :=
  ⟨-c*u.z, u.x-b*u.z, u.y-a*u.z⟩

omit [Field K] in
theorem Col.eq {u v : Col K} (h₁ : u.x = v.x) (h₂ : u.y = v.y)
    (h₃ : u.z = v.z) : u = v := by
  cases u
  cases v
  simp_all

theorem cramer (u v w r : Col K) (h : det u v w ≠ 0) (hz : det u v r = 0) :
    ∃ s t, r = comb s t u v := by
  let n := det u v w
  let s := det r v w / n
  let t := det u r w / n
  have hs : s*n = det r v w := Field.div_mul_cancel h
  have ht : t*n = det u r w := Field.div_mul_cancel h
  have expand (p : Col K → K) (hp : p = Col.x ∨ p = Col.y ∨ p = Col.z) :
      n * p r = det r v w * p u + det u r w * p v + det u v r * p w := by
    rcases hp with h|h|h <;> rw [h] <;> unfold n det <;> grind
  have hcoord (p : Col K → K) (hp : p = Col.x ∨ p = Col.y ∨ p = Col.z) :
      p r = s * p u + t * p v := by
    have he := expand p hp
    rw [hz,← hs,← ht] at he
    have hn : n ≠ 0 := h
    grind
  exact ⟨s,t,Col.eq (hcoord _ (Or.inl rfl)) (hcoord _ (Or.inr (Or.inl rfl)))
    (hcoord _ (Or.inr (Or.inr rfl)))⟩

theorem shift_comb (a b c s t : K) (u v : Col K) :
    step a b c (comb s t u v) = comb s t (step a b c u) (step a b c v) := by
  apply Col.eq <;> simp only [step,comb] <;> grind

theorem det_comb (s t : K) (u v w : Col K) :
    det (comb s t u v) (comb s t v w) u = t*t*det u v w := by
  simp only [det,comb]
  grind

theorem fibre (a b c : K) (u r : Col K)
    (hn : det u (step a b c u) (step a b c (step a b c u)) ≠ 0)
    (h : det u (step a b c u) r = 0)
    (k : det r (step a b c r) u = 0) :
    ∃ s, r.x = s*u.x ∧ r.y = s*u.y ∧ r.z = s*u.z := by
  obtain ⟨s,t,hr⟩ := cramer _ _ _ _ hn h
  rw [hr,shift_comb,det_comb] at k
  have ht : t = 0 := by grind
  exact ⟨s,by rw [hr,ht]; simp only [comb]; grind⟩

def col (D : Cubic K) (x : K) : Col K := ⟨D.c x,D.b x,D.a x⟩

theorem det_norm (P D : Cubic K) (x : K) :
    det (col D x) (step (P.a x) (P.b x) (P.c x) (col D x))
      (step (P.a x) (P.b x) (P.c x) (step (P.a x) (P.b x) (P.c x) (col D x))) =
      norm P D x := by
  simp only [det,col,step,norm,norm3,z0,z1,z2]
  grind

theorem det_seven (P D R : Cubic K) (x : K) :
    det (col D x) (step (P.a x) (P.b x) (P.c x) (col D x)) (col R x) =
      check7 P D R x := by
  simp only [det,col,step,check7,z0,z1,z2]
  grind

theorem good_fibre (P D R : Cubic K) (x : K) (hn : norm P D x ≠ 0)
    (hd : check7 P D R x = 0) (hr : check7 P R D x = 0) :
    ∃ s, R.a x = s*D.a x ∧ R.b x = s*D.b x ∧ R.c x = s*D.c x := by
  rw [← det_norm] at hn
  rw [← det_seven] at hd hr
  obtain ⟨s,hc,hb,ha⟩ := fibre _ _ _ _ _ hn hd hr
  exact ⟨s,ha,hb,hc⟩

#print axioms good_fibre
/-- Interpret the coefficient triple as a quadratic in y. -/
def red (D : Cubic K) (x y : K) := (D.a x*y+D.b x)*y+D.c x

def adjust (R D : Cubic K) (s : K) : Cubic K :=
  ⟨fun x => R.a x-s*D.a x,fun x => R.b x-s*D.b x,fun x => R.c x-s*D.c x⟩

variable {P D R : Cubic K}

theorem adjust_valid (hr : R.valid) (hd : D.valid) (s : K) :
    (adjust R D s).valid :=
  ⟨hr.1.sub (hd.1.scale s),hr.2.1.sub (hd.2.1.scale s),hr.2.2.sub (hd.2.2.scale s)⟩

theorem red_adjust (R D : Cubic K) (s x y : K) :
    red (adjust R D s) x y = red R x y - s * red D x y := by
  simp only [red,adjust]
  grind

theorem norm_scale (a b c d e f s : K) :
    norm3 a b c (s*d) (s*e) (s*f) = s*s*s*norm3 a b c d e f := by
  unfold norm3 z0 z1 z2
  grind

theorem check_zero (hp : P.valid) (hd : D.valid) (hr : R.valid)
    (xs : List K) (hx : xs.Nodup) (h8 : 8 ≤ xs.length)
    (hon : ∀ z ∈ xs, ∃ w, P.value z w = 0 ∧ red D z w = 0 ∧ red R z w = 0) :
    ∀ x, check7 P D R x = 0 := by
  apply (check7_deg hp hd hr).many xs hx _ h8
  intro x h
  obtain ⟨y,h₁,h₂,h₃⟩ := hon x h
  obtain ⟨h₄,h₅⟩ := at_zero _ _ _ (D.a x) (D.b x) (D.c x) y h₁ h₂
  unfold check7
  rw [h₄,h₅]
  unfold red at h₃
  grind

theorem vanish_all (big : Many K) (hp : P.valid) (hd : D.valid)
    (hn : Nonzero (norm P D)) {g : K → K} (hg : Poly g)
    (h : ∀ x, norm P D x ≠ 0 → g x = 0) : ∀ x, g x = 0 := by
  apply Poly.cancel big (norm_deg hp hd).poly hg hn
  intro x
  by_cases he : norm P D x = 0
  · rw [he]; grind
  · rw [h x he]; grind

/-- The two degree-seven checks imply proportionality on all good
    fibres. An extra double root forces the multiplier to be constant. -/
theorem red_pencil (big : Many K) (hp : P.valid) (hd : D.valid) (hr : R.valid)
    (hn : Nonzero (norm P D))
    (xs : List K) (hx : xs.Nodup) (h8 : 8 ≤ xs.length)
    (hon : ∀ z ∈ xs, ∃ w, P.value z w = 0 ∧ red D z w = 0 ∧ red R z w = 0) :
    ∃ s, ∀ x y, red R x y = s * red D x y := by
  have f := check_zero hp hd hr xs hx h8 hon
  have g := check_zero hp hr hd xs hx h8 (by
    intro z hz
    obtain ⟨w,a,b,c⟩ := hon z hz
    exact ⟨w,a,c,b⟩)
  obtain ⟨x₀,h₀⟩ := hn
  obtain ⟨s,sa,sb,sc⟩ := good_fibre P D R x₀ h₀ (f x₀) (g x₀)
  let S := adjust R D s
  have hs : S.valid := adjust_valid hr hd s
  have hx₀ : x₀ ∉ xs := by
    intro h
    obtain ⟨y,a,b,_⟩ := hon x₀ h
    exact h₀ (common_zero _ _ _ (D.a x₀) (D.b x₀) (D.c x₀) y a b)
  have zero : ∀ x, norm P S x = 0 := by
    intro x
    apply Classical.byContradiction
    intro hn'
    apply not_double big (norm_deg hp hs) ⟨x,hn'⟩ xs (List.nodup_cons.mpr ⟨hx₀,hx⟩) h8
    · intro z hz
      obtain ⟨w,a,b,c⟩ := hon z hz
      apply common_zero _ _ _ _ _ _ w a
      change red (adjust R D s) z w = 0
      rw [red_adjust,b,c]
      grind
    · have ha : S.a x₀ = 0 := by simp only [S,adjust,sa]; grind
      have hb : S.b x₀ = 0 := by simp only [S,adjust,sb]; grind
      have hc : S.c x₀ = 0 := by simp only [S,adjust,sc]; grind
      apply double_norm hp hs <;> simp only [z0,z1,z2,ha,hb,hc] <;> grind
  have vanish (x : K) (h : norm P D x ≠ 0) : S.a x = 0 ∧ S.b x = 0 ∧ S.c x = 0 := by
    obtain ⟨r,ra,rb,rc⟩ := good_fibre P D R x h (f x) (g x)
    have ha : S.a x = (r-s)*D.a x := by simp only [S,adjust,ra]; grind
    have hb : S.b x = (r-s)*D.b x := by simp only [S,adjust,rb]; grind
    have hc : S.c x = (r-s)*D.c x := by simp only [S,adjust,rc]; grind
    have he := zero x
    unfold norm at h he
    rw [ha,hb,hc,norm_scale] at he
    have he' : r-s = 0 := by grind
    rw [ha,hb,hc,he']
    grind
  have va := vanish_all big hp hd ⟨x₀,h₀⟩ hs.1.poly (fun x h => (vanish x h).1)
  have vb := vanish_all big hp hd ⟨x₀,h₀⟩ hs.2.1.poly (fun x h => (vanish x h).2.1)
  have vc := vanish_all big hp hd ⟨x₀,h₀⟩ hs.2.2.poly (fun x h => (vanish x h).2.2)
  refine ⟨s,?_⟩
  intro x y
  have he : red S x y = 0 := by unfold red; rw [va,vb,vc]; grind
  rw [show S = adjust R D s from rfl,red_adjust] at he
  grind

#print axioms red_pencil

/-- Remove the y^3 coefficient after a shear. The input can have
    arbitrary total degree at most three, including a line or conic. -/
def Form.reduce (H : Form K) (t : K) (P : Cubic K) : Cubic K :=
  adjust
    ⟨fun x => (3*H.c30*t*t+2*H.c21*t+H.c12)*x + (H.c20*t*t+H.c11*t+H.c02),
     fun x => ((3*H.c30*t+H.c21)*x+(2*H.c20*t+H.c11))*x + (H.c10*t+H.c01),
     fun x => ((H.c30*x+H.c20)*x+H.c10)*x+H.c00⟩ P (H.top t)

theorem reduce_valid (H : Form K) (t : K) (hp : P.valid) :
    (H.reduce t P).valid :=
  adjust_valid ⟨linear_poly _ _,quadratic_poly _ _ _,cubic_poly _ _ _ _⟩ hp _

theorem reduce_value (H : Form K) (t : K) (P : Cubic K) (x y : K) :
    red (H.reduce t P) x y = H.value (x+t*y) y - H.top t * P.value x y := by
  rw [Form.reduce,red_adjust]
  simp only [red,Cubic.value,eval3,Form.value,Form.top]
  grind

theorem red_difference (P Q : Cubic K) (x y : K) :
    red (difference P Q) x y = Q.value x y - P.value x y := by
  simp only [difference,red,Cubic.value,eval3]
  grind

variable {F G H : Form K}

/-- A nonzero norm in every direction preserving top degree. -/
def properPair (F G : Form K) : Prop :=
  ∀ t, F.top t ≠ 0 → G.top t ≠ 0 →
    Nonzero (norm (F.shear t) (difference (F.shear t) (G.shear t)))

theorem proper_of_noLine (big : Many K) (hl : F.noLine) (hfg : differentForms F G) :
    properPair F G := by
  intro t h₁ h₂
  have hp := shear_valid F t
  exact norm_nonzero hp (difference_valid hp (shear_valid G t))
    (no_root_of_no_line big hp (shear_noLine h₁ hl)) (difference_ne (shear_ne h₁ h₂ hfg))

def inPencil (F G H : Form K) : Prop :=
  ∃ a b : K, ∀ x y, H.value x y = a*F.value x y + b*G.value x y

theorem proper_pencil (big : Many K) (hf : F.full) (hg : G.full)
    (pair : properPair F G) (ps : List (Pt K)) (hn : ps.Nodup) (h8 : 8 ≤ ps.length)
    (hon : ∀ p ∈ ps, F.value p.1 p.2 = 0 ∧ G.value p.1 p.2 = 0 ∧ H.value p.1 p.2 = 0) :
    inPencil F G H := by
  obtain ⟨t,ht,ht',hd⟩ := choose_shear big hf hg hn
  have hp := shear_valid F t
  have hq := shear_valid G t
  have aux : ∀ u ∈ ps.map (project t), ∃ w, (F.shear t).value u w = 0 ∧
      red (difference (F.shear t) (G.shear t)) u w = 0 ∧
      red (H.reduce t (F.shear t)) u w = 0 := by
    intro u hu
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hu
    obtain ⟨h₁,h₂,h₃⟩ := hon p hp'
    have a := (shear_zero ht p).mpr h₁
    have b := (shear_zero ht' p).mpr h₂
    refine ⟨p.2,a,?_,?_⟩
    · rw [red_difference,a,b]
      grind
    · rw [reduce_value,a,show project t p + t*p.2 = p.1 by unfold project; grind,h₃]
      grind
  obtain ⟨s,hs⟩ := red_pencil big hp (difference_valid hp hq) (reduce_valid H t hp)
    (pair t ht ht') _ hd (by simpa using h8) aux
  refine ⟨(H.top t-s)/F.top t,s/G.top t,?_⟩
  intro x y
  have he := hs (x-t*y) y
  rw [reduce_value,red_difference,show (x-t*y)+t*y = x by grind] at he
  rw [← shear_at ht,← shear_at ht']
  have ha : (H.top t-s)/F.top t * F.top t = H.top t-s := Field.div_mul_cancel ht
  have hb : s/G.top t * G.top t = s := Field.div_mul_cancel ht'
  grind

/-- A third cubic (also of lower degree) through eight common points
    lies in the span of the first two. No ninth point is assumed. -/
theorem affine_pencil (big : Many K) (hf : F.full) (hl : F.noLine) (hg : G.full)
    (hfg : differentForms F G) (ps : List (Pt K)) (hn : ps.Nodup) (h8 : 8 ≤ ps.length)
    (hon : ∀ p ∈ ps, F.value p.1 p.2 = 0 ∧ G.value p.1 p.2 = 0 ∧ H.value p.1 p.2 = 0) :
    inPencil F G H :=
  proper_pencil big hf hg (proper_of_noLine big hl hfg) ps hn h8 hon

theorem inPencil.contains (h : inPencil F G H) {x y : K}
    (hf : F.value x y = 0) (hg : G.value x y = 0) : H.value x y = 0 := by
  obtain ⟨a,b,e⟩ := h
  rw [e,hf,hg]
  grind

#print axioms proper_pencil
#print axioms affine_pencil
#print axioms inPencil.contains

end OrchardPlane
