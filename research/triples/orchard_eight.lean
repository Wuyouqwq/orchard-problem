import triples.orchard_shear

/- A finite Cayley-Bacharach argument via a degree-seven consistency
   determinant. A deficient last fibre would double a root of the norm. -/
namespace OrchardPlane
open Lean.Grind
set_option maxHeartbeats 5000000

variable {K : Type} [Field K] {x₀ : K} {f g : K → K}

def Double (x₀ : K) (f : K → K) : Prop :=
  ∃ d, Poly d ∧ d x₀ = 0 ∧ ∀ x, f x = (x-x₀)*d x

theorem Double.sub (hf : Double x₀ f) (hg : Double x₀ g) :
    Double x₀ (fun x => f x - g x) := by
  obtain ⟨d,hd,hd₀,he⟩ := hf
  obtain ⟨e,hh,hh₀,ht⟩ := hg
  refine ⟨_,hd.sub hh,by grind,?_⟩
  intro x
  have := he x
  have := ht x
  grind

theorem two_zeros (hf : Poly f) (hg : Poly g) (ha : f x₀ = 0) (hb : g x₀ = 0) :
    Double x₀ (fun x => f x * g x) := by
  obtain ⟨_,hd⟩ := hf
  obtain ⟨d,dh,de⟩ := hd.up x₀
  refine ⟨_,dh.poly.mul hg,by grind,?_⟩
  intro x
  have := de x
  grind

theorem not_double (big : Many K) (hf : Deg 9 f) (hn : Nonzero f)
    (xs : List K) (hx : (x₀::xs).Nodup) (hl : 8 ≤ xs.length)
    (hz : ∀ x ∈ xs, f x = 0) : ¬ Double x₀ f := by
  rintro ⟨d,hd,hd₀,he⟩
  obtain ⟨s,hs,hs'⟩ := hf x₀
  have hf₀ : f x₀ = 0 := by have := he x₀; grind
  have ha : ∀ x, s x - d x = 0 := by
    apply unique_off big (hs.poly.sub hd) x₀
    intro x hne
    have := hs' x
    have := he x
    grind
  have hb : ∀ x ∈ x₀::xs, s x = 0 := by
    intro x h
    rcases List.mem_cons.mp h with h|h
    · subst x
      have := ha x₀
      grind
    have hne : x ≠ x₀ := by intro eq; subst x; exact (List.nodup_cons.mp hx).1 h
    have := hz x h
    have := hs' x
    grind
  have hz' := hs.many _ hx hb (by simp; omega)
  obtain ⟨t,ht⟩ := hn
  have := hz' t
  have := hs' t
  grind

/-- The cofactors from two columns of the norm matrix satisfy a
    Vandermonde relation on a common fibre. -/
theorem at_zero (a b c d e f y : K)
    (h : eval3 a b c y 1 = 0) (k : (d*y+e)*y+f = 0) :
    z1 a c d e f = y*z0 a b d e f ∧ z2 b c d e f = y*y*z0 a b d e f := by
  unfold eval3 at h
  have hc : c = -((y+a)*y+b)*y := by grind
  have hf : f = -(d*y+e)*y := by grind
  rw [hc,hf]
  unfold z0 z1 z2
  constructor <;> grind

def w2 (a b d e f l : K) := f-b*d-a*(e-a*d) - l*(e-a*d)
def w1 (a b c d e f l : K) := c*d+b*(e-a*d) + l*(f-b*d)
def w0 (a c d e l : K) := c*(e-a*d) - l*(c*d)

theorem column_sub (a b c d e f l : K) :
    norm3 a b c d e f =
      z2 b c d e f * w2 a b d e f l -
      z1 a c d e f * w1 a b c d e f l -
      z0 a b d e f * w0 a c d e l := by
  unfold norm3 z0 z1 z2 w0 w1 w2
  grind

theorem bad_column (a b c d e f : K) (h₀ : z0 a b d e f = 0)
    (h₁ : z1 a c d e f = 0) (h₂ : z2 b c d e f = 0) :
    ∃ l, w2 a b d e f l = 0 ∧ w1 a b c d e f l = 0 ∧ w0 a c d e l = 0 := by
  unfold z0 at h₀
  unfold z1 at h₁
  unfold z2 at h₂
  by_cases hd : d = 0
  · refine ⟨0,?_⟩
    unfold w0 w1 w2
    have he : e = 0 := by grind
    have hf : f = 0 := by grind
    grind
  · let l := (e-a*d)/d
    have hl : l*d = e-a*d := Field.div_mul_cancel hd
    have he : l*e = f-b*d := by grind
    have hf : l*f = -(c*d) := by grind
    refine ⟨l,?_⟩
    unfold w0 w1 w2
    grind

variable {P D R : Cubic K}

theorem double_norm (hp : P.valid) (hd : D.valid)
    (h₀ : z0 (P.a x₀) (P.b x₀) (D.a x₀) (D.b x₀) (D.c x₀) = 0)
    (h₁ : z1 (P.a x₀) (P.c x₀) (D.a x₀) (D.b x₀) (D.c x₀) = 0)
    (h₂ : z2 (P.b x₀) (P.c x₀) (D.a x₀) (D.b x₀) (D.c x₀) = 0) :
    Double x₀ (norm P D) := by
  obtain ⟨l,hw₂,hw₁,hw₀⟩ := bad_column _ _ _ _ _ _ h₀ h₁ h₂
  obtain ⟨p₀,p₁,p₂⟩ := minors hp hd
  have hu := (Deg.const 0 l).poly
  have ht := hd.2.1.poly.sub (hp.1.poly.mul hd.1.poly)
  have hb := hd.2.2.poly.sub (hp.2.1.poly.mul hd.1.poly)
  have hc := hp.2.2.poly.mul hd.1.poly
  have b₂ := two_zeros p₂.poly ((hb.sub (hp.1.poly.mul ht)).sub (hu.mul ht)) h₂ hw₂
  have b₁ := two_zeros p₁.poly ((hc.add (hp.2.1.poly.mul ht)).add (hu.mul hb)) h₁ hw₁
  have b₀ := two_zeros p₀.poly ((hp.2.2.poly.mul ht).sub (hu.mul hc)) h₀ hw₀
  have eq : norm P D = (fun x =>
      z2 (P.b x) (P.c x) (D.a x) (D.b x) (D.c x) *
        w2 (P.a x) (P.b x) (D.a x) (D.b x) (D.c x) l -
      z1 (P.a x) (P.c x) (D.a x) (D.b x) (D.c x) *
        w1 (P.a x) (P.b x) (P.c x) (D.a x) (D.b x) (D.c x) l -
      z0 (P.a x) (P.b x) (D.a x) (D.b x) (D.c x) *
        w0 (P.a x) (P.c x) (D.a x) (D.b x) l) :=
    funext (fun _ => column_sub _ _ _ _ _ _ _)
  rw [eq]
  exact (b₂.sub b₁).sub b₀

def check7 (P D R : Cubic K) (x : K) :=
  z0 (P.a x) (P.b x) (D.a x) (D.b x) (D.c x) * R.c x +
  z1 (P.a x) (P.c x) (D.a x) (D.b x) (D.c x) * R.b x +
  z2 (P.b x) (P.c x) (D.a x) (D.b x) (D.c x) * R.a x

theorem check7_deg (hp : P.valid) (hd : D.valid) (hr : R.valid) :
    Deg 7 (check7 P D R) := by
  obtain ⟨h₀,h₁,h₂⟩ := minors hp hd
  exact ((h₀.mul hr.2.2).add (h₁.mul hr.2.1)).add (h₂.mul hr.1)

variable {Q T : Cubic K} {x y : K}

theorem cofactor_values (hp : P.value x y = 0) (hq : Q.value x y = 0)
    (D : Cubic K) (hd : D = difference P Q) :
    z1 (P.a x) (P.c x) (D.a x) (D.b x) (D.c x) =
      y * z0 (P.a x) (P.b x) (D.a x) (D.b x) (D.c x) ∧
    z2 (P.b x) (P.c x) (D.a x) (D.b x) (D.c x) =
      y*y*z0 (P.a x) (P.b x) (D.a x) (D.b x) (D.c x) := by
  apply at_zero _ _ _ _ _ _ y hp
  subst D
  simp only [difference]
  unfold Cubic.value eval3 at hp hq
  grind

theorem check7_value (hp : P.value x y = 0) (hq : Q.value x y = 0)
    (T : Cubic K) :
    check7 P (difference P Q) (difference P T) x =
      z0 (P.a x) (P.b x) ((difference P Q).a x) ((difference P Q).b x)
        ((difference P Q).c x) * T.value x y := by
  obtain ⟨h₁,h₂⟩ := cofactor_values hp hq (difference P Q) rfl
  unfold check7
  rw [h₁,h₂]
  simp only [difference]
  unfold Cubic.value eval3 at hp ⊢
  grind

theorem monic_eight (big : Many K) (hp : P.valid) (hl : P.noLine)
    (hq : Q.valid) (ht : T.valid) (hne : P ≠ Q)
    (xs : List K) (hx : (x::xs).Nodup) (h8 : 8 ≤ xs.length)
    (hon : ∀ z ∈ xs, ∃ w, P.value z w = 0 ∧ Q.value z w = 0 ∧ T.value z w = 0)
    (h₁ : P.value x y = 0) (h₂ : Q.value x y = 0) : T.value x y = 0 := by
  have hd := difference_valid hp hq
  have hr := difference_valid hp ht
  have check := (check7_deg hp hd hr).many xs (List.nodup_cons.mp hx).2 (by
    intro z hz
    obtain ⟨w,hw,hq',ht'⟩ := hon z hz
    rw [check7_value hw hq',ht']
    grind) h8 x
  rw [check7_value h₁ h₂] at check
  apply Classical.byContradiction
  intro hf
  have hz : z0 (P.a x) (P.b x) ((difference P Q).a x) ((difference P Q).b x)
      ((difference P Q).c x) = 0 := by grind
  obtain ⟨hb,hc⟩ := cofactor_values h₁ h₂ (difference P Q) rfl
  rw [hz] at hb hc
  have db := double_norm hp hd hz (by rw [hb]; grind) (by rw [hc]; grind)
  have nn := norm_nonzero hp hd (no_root_of_no_line big hp hl) (difference_ne hne)
  exact not_double big (norm_deg hp hd) nn xs hx h8 (fun z hz' => by
    obtain ⟨w,hw,hq',_⟩ := hon z hz'
    exact norm_vanish hw hq') db

variable {F G H : Form K}

theorem three_shear (big : Many K) (hf : F.full) (hg : G.full) (hh : H.full)
    {ps : List (Pt K)} (hn : ps.Nodup) :
    ∃ t, F.top t ≠ 0 ∧ G.top t ≠ 0 ∧ H.top t ≠ 0 ∧ (ps.map (project t)).Nodup := by
  have h := Nonzero.mul big (top_poly F) (top_poly G)
    (top_nonzero big hf) (top_nonzero big hg)
  have h' := Nonzero.mul big ((top_poly F).mul (top_poly G)) (top_poly H)
    h (top_nonzero big hh)
  obtain ⟨hp,hq⟩ := distinct_poly big ps hn
  obtain ⟨t,ht⟩ := Nonzero.mul big (((top_poly F).mul (top_poly G)).mul (top_poly H)) hp h' hq
  exact ⟨t,by grind,by grind,by grind,distinct_ok (by grind)⟩

theorem shear_zero {t : K} (ht : F.top t ≠ 0) (p : Pt K) :
    (F.shear t).value (project t p) p.2 = 0 ↔ F.value p.1 p.2 = 0 := by
  unfold project
  rw [← shear_at ht]
  constructor <;> intro h <;> grind

/-- If F,G have nine distinct common points and H passes through eight,
    it also passes through the ninth. Only F must have no line.
    No independence or interpolation hypothesis is made on those points. -/
theorem affine_eight (big : Many K) (hf : F.full) (hl : F.noLine) (hg : G.full)
    (hh : H.full) (hfg : differentForms F G) (p : Pt K) (ps : List (Pt K))
    (hn : (p::ps).Nodup) (h8 : 8 ≤ ps.length)
    (hon : ∀ z ∈ ps, F.value z.1 z.2 = 0 ∧ G.value z.1 z.2 = 0 ∧ H.value z.1 z.2 = 0)
    (h₁ : F.value p.1 p.2 = 0) (h₂ : G.value p.1 p.2 = 0) : H.value p.1 p.2 = 0 := by
  obtain ⟨t,ht,hg',hh',hd⟩ := three_shear big hf hg hh hn
  rw [← shear_zero hh' p]
  apply monic_eight big (shear_valid F t) (shear_noLine ht hl)
    (shear_valid G t) (shear_valid H t) (shear_ne ht hg' hfg)
    (ps.map (project t)) hd (by simpa using h8) _
    ((shear_zero ht p).mpr h₁) ((shear_zero hg' p).mpr h₂)
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  obtain ⟨a,b,c⟩ := hon q hq
  exact ⟨q.2,(shear_zero ht q).mpr a,(shear_zero hg' q).mpr b,(shear_zero hh' q).mpr c⟩

#print axioms not_double
#print axioms double_norm
#print axioms check7_deg
#print axioms monic_eight
#print axioms affine_eight

end OrchardPlane
