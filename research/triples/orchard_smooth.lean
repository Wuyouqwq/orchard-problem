import triples.orchard_pencil
import triples.orchard_plane_matrix

/- Nine distinct intersections leave no room for a singular point.
   Use a translation in y and polynomial double roots, without a
   smoothness or a local intersection multiplicity library. -/
namespace OrchardPlane
open Lean.Grind
set_option maxHeartbeats 10000000

variable {K : Type} [Field K] {x₀ : K} {f g : K → K}

theorem Double.add (hf : Double x₀ f) (hg : Double x₀ g) :
    Double x₀ (fun x => f x + g x) := by
  obtain ⟨d,hd,hd₀,he⟩ := hf
  obtain ⟨e,hh,hh₀,ht⟩ := hg
  refine ⟨_,hd.add hh,by grind,?_⟩
  intro x
  have := he x
  have := ht x
  grind

theorem Double.mul (hf : Double x₀ f) (hg : Poly g) :
    Double x₀ (fun x => f x * g x) := by
  obtain ⟨d,hd,hd₀,he⟩ := hf
  refine ⟨_,hd.mul hg,by grind,?_⟩
  intro x
  have := he x
  grind

theorem Double.at_root (hf : Double x₀ f) : f x₀ = 0 := by
  obtain ⟨d,_,_,he⟩ := hf
  have := he x₀
  grind

variable {P D Q : Cubic K}

/-- At the origin of the fibre, c vanishes twice while b and f
    vanish at least once. The cubic norm vanishes at least twice. -/
theorem double_singular (hp : P.valid) (hd : D.valid)
    (hb : P.b x₀ = 0) (hc : Double x₀ P.c) (hf : D.c x₀ = 0) :
    Double x₀ (norm P D) := by
  have ha := hp.1.poly
  have b := hp.2.1.poly
  have c := hp.2.2.poly
  have d := hd.1.poly
  have e := hd.2.1.poly
  have f := hd.2.2.poly
  have cd := c.mul d
  have m := e.sub (ha.mul d)
  have n := f.sub (b.mul d)
  have hc₀ := hc.at_root
  have h₁ := two_zeros f n hf (by grind)
  have h₂ := (hc.mul e).mul d
  have h₃ := (h₁.add h₂).mul (n.sub (ha.mul m))
  have h₄ := two_zeros ((((ha.mul d).mul f).sub (e.mul f)).sub (cd.mul d))
    (cd.add (b.mul m)) (x₀ := x₀) (by grind) (by grind)
  have h₅ := (hc.mul m).mul ((e.mul m).sub (d.mul n))
  have he : norm P D = (fun x =>
      (D.c x*(D.c x-P.b x*D.a x)+P.c x*D.b x*D.a x) *
        (D.c x-P.b x*D.a x-P.a x*(D.b x-P.a x*D.a x)) -
      (P.a x*D.a x*D.c x-D.b x*D.c x-P.c x*D.a x*D.a x) *
        (P.c x*D.a x+P.b x*(D.b x-P.a x*D.a x)) -
      P.c x*(D.b x-P.a x*D.a x) *
        (D.b x*(D.b x-P.a x*D.a x)-D.a x*(D.c x-P.b x*D.a x))) := by
    funext x
    unfold norm norm3 z0 z1 z2
    grind
  rw [he]
  exact (h₃.sub h₄).sub h₅

def Cubic.trans (P : Cubic K) (y : K) : Cubic K :=
  ⟨fun x => P.a x + 3*y,
   fun x => P.b x + 2*y*P.a x + 3*y*y,
   fun x => P.value x y⟩

theorem trans_valid (hp : P.valid) (y : K) : (P.trans y).valid := by
  refine ⟨hp.1.add (Deg.const 1 _),?_,line_deg _ hp (Deg.const 1 y)⟩
  exact (hp.2.1.add (hp.1.up.scale (2*y))).add (Deg.const 2 _)

theorem norm_trans (P Q : Cubic K) (y : K) :
    norm (P.trans y) (difference (P.trans y) (Q.trans y)) = norm P (difference P Q) := by
  funext x
  simp only [norm,norm3,z0,z1,z2,Cubic.trans,Cubic.value,difference,eval3]
  grind

theorem translated_double (hp : P.valid) (hq : Q.valid) (y : K)
    (hb : (P.trans y).b x₀ = 0) (hc : Double x₀ (fun x => P.value x y))
    (hg : Q.value x₀ y = 0) : Double x₀ (norm P (difference P Q)) := by
  rw [← norm_trans P Q y]
  have hp' := trans_valid hp y
  apply double_singular hp' (difference_valid hp' (trans_valid hq y)) hb hc
  change Q.value x₀ y - P.value x₀ y = 0
  have := hc.at_root
  grind

#print axioms translated_double
def Form.dx (F : Form K) (x y : K) :=
  (3*F.c30*x+2*F.c20)*x+F.c10+(2*F.c21*x+F.c11)*y+F.c12*y*y

def Form.dy (F : Form K) (x y : K) :=
  (F.c21*x+F.c11)*x+F.c01+2*(F.c12*x+F.c02)*y+3*F.c03*y*y

def Form.smooth (F : Form K) (p : Pt K) := F.dx p.1 p.2 ≠ 0 ∨ F.dy p.1 p.2 ≠ 0

variable {F G : Form K} {t : K} {p : Pt K}

theorem horizontal_double (ht : F.top t ≠ 0) (hf : F.value p.1 p.2 = 0)
    (hx : F.dx p.1 p.2 = 0) :
    Double (project t p) (fun x => (F.shear t).value x p.2) := by
  let u := project t p
  let m := 3*F.c30*p.1+F.c20+F.c21*p.2
  let d := fun x => (F.top t)⁻¹ * ((x-u)*(F.c30*(x-u)+m))
  have h := Deg.coord.sub (Deg.const 1 u)
  have hd : Poly d := ((h.mul ((h.scale F.c30).add (Deg.const 1 m))).scale _).poly
  refine ⟨d,hd,by unfold d u; grind,?_⟩
  intro x
  have e : F.value (x+t*p.2) p.2 = (x-u)*((x-u)*(F.c30*(x-u)+m)) := by
    unfold Form.value at hf ⊢
    unfold Form.dx at hx
    unfold m u project
    grind
  have he := shear_eq ht x p.2
  rw [e] at he
  have hi := Field.mul_inv_cancel ht
  change (F.shear t).value x p.2 = (x-u)*d x
  unfold d
  grind

theorem vertical_zero (ht : F.top t ≠ 0) (hx : F.dx p.1 p.2 = 0)
    (hy : F.dy p.1 p.2 = 0) : ((F.shear t).trans p.2).b (project t p) = 0 := by
  have he : F.top t * ((F.shear t).trans p.2).b (project t p) =
      t * F.dx p.1 p.2 + F.dy p.1 p.2 := by
    have hi := Field.mul_inv_cancel ht
    simp only [Cubic.trans,Form.shear,project,Form.dx,Form.dy]
    generalize hv : (F.top t)⁻¹ = v at *
    unfold Form.top at hi ⊢
    grind
  rw [hx,hy] at he
  grind

theorem proper_smooth (big : Many K) (hf : F.full) (hg : G.full) (pair : properPair F G)
    (ps : List (Pt K)) (hn : (p::ps).Nodup) (h8 : 8 ≤ ps.length)
    (hon : ∀ q ∈ ps, F.value q.1 q.2 = 0 ∧ G.value q.1 q.2 = 0)
    (h₁ : F.value p.1 p.2 = 0) (h₂ : G.value p.1 p.2 = 0) : F.smooth p := by
  obtain ⟨t,ht,hg',hd⟩ := choose_shear big hf hg hn
  have hp := shear_valid F t
  have hq := shear_valid G t
  apply Classical.byContradiction
  intro h
  have hx : F.dx p.1 p.2 = 0 := Classical.byContradiction (fun hx => h (.inl hx))
  have hy : F.dy p.1 p.2 = 0 := Classical.byContradiction (fun hy => h (.inr hy))
  have db := translated_double hp hq p.2 (vertical_zero (p:=p) ht hx hy)
    (horizontal_double (p:=p) ht h₁ hx) ((shear_zero hg' p).mpr h₂)
  apply not_double big (norm_deg hp (difference_valid hp hq)) (pair t ht hg')
    (ps.map (project t)) hd (by simpa using h8) _ db
  intro x h
  obtain ⟨q,hq',rfl⟩ := List.mem_map.mp h
  obtain ⟨a,b⟩ := hon q hq'
  exact norm_vanish ((shear_zero ht q).mpr a) ((shear_zero hg' q).mpr b)

theorem affine_smooth (big : Many K) (hf : F.full) (hl : F.noLine) (hg : G.full)
    (hfg : differentForms F G)
    (ps : List (Pt K)) (hn : (p::ps).Nodup) (h8 : 8 ≤ ps.length)
    (hon : ∀ q ∈ ps, F.value q.1 q.2 = 0 ∧ G.value q.1 q.2 = 0)
    (h₁ : F.value p.1 p.2 = 0) (h₂ : G.value p.1 p.2 = 0) : F.smooth p :=
  proper_smooth big hf hg (proper_of_noLine big hl hfg) ps hn h8 hon h₁ h₂

#print axioms proper_smooth
#print axioms affine_smooth

section Matrix
variable {α β : Type} {C : List α} {P : List β} {a : α → Int}
variable {m : α → β → Int} {F : α → Form K} {z : β → Pt K}
variable {i j k : α}

omit [Field K] in
theorem points_eq {p q : β} (h : (P.map z).Nodup) (hp : p ∈ P) (hq : q ∈ P)
    (he : z p = z q) : p = q := by
  induction P with
  | nil => simp at hp
  | cons a t ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hp with rfl|h₁ <;> rcases List.mem_cons.mp hq with rfl|h₂
    · rfl
    · exact (hn (List.mem_map.mpr ⟨q,h₂,he.symm⟩)).elim
    · exact (hn (List.mem_map.mpr ⟨p,h₁,he⟩)).elim
    · exact ih ht h₁ h₂

theorem Rows.common_zeros (r : Rows C P a m F z)
    (hi : i ∈ C) (hj : j ∈ C) (hk : k ∈ C) :
    ∀ q ∈ (overlap m i j k P).map z, (F i).value q.1 q.2 = 0 ∧
      (F j).value q.1 q.2 = 0 ∧ (F k).value q.1 q.2 = 0 := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hp',ok⟩ := List.mem_filter.mp hp
  obtain ⟨e,f,g⟩ := _root_.of_decide_eq_true ok
  exact ⟨r.selected i hi p hp' e,r.selected j hj p hp' f,r.selected k hk p hp' g⟩

theorem Rows.pencil (r : Rows C P a m F z) (big : Many K)
    (hi : i ∈ C) (hj : j ∈ C) (hk : k ∈ C) (hne : i ≠ j)
    (h8 : 8 ≤ (overlap m i j k P).length) : inPencil (F i) (F j) (F k) := by
  have sub : (overlap m i j k P).Sublist P := List.filter_sublist
  exact affine_pencil big (r.full i hi) (r.line i hi) (r.full j hj)
    (r.distinct i hi j hj hne) _ ((sub.map z).nodup r.points) (by simpa using h8)
    (r.common_zeros hi hj hk)

/-- Smooth originals suffice, including when some rows also mark
    singular points. The third curve may omit its singular originals. -/
theorem Rows.smooth_closed (r : Rows C P a m F z) (big : Many K)
    (hi : i ∈ C) (hj : j ∈ C) (hk : k ∈ C) (hne : i ≠ j)
    (h8 : 8 ≤ (overlap m i j k P).length)
    (complete : ∀ p ∈ P, (F k).value (z p).1 (z p).2 = 0 → (F k).smooth (z p) → m k p = 1)
    {p : β} (hp : p ∈ P) (h₁ : m i p = 1) (h₂ : m j p = 1) : m k p = 1 := by
  by_cases hk' : k = i
  · rwa [hk']
  by_cases h : p ∈ overlap m i j k P
  · obtain ⟨_,ok⟩ := List.mem_filter.mp h
    exact (_root_.of_decide_eq_true ok).2.2
  have hz := r.selected i hi p hp h₁
  have hu := (r.pencil big hi hj hk hne h8).contains hz (r.selected j hj p hp h₂)
  apply complete p hp hu
  have hs : (overlap m i j k P).Sublist P := List.filter_sublist
  have hx : z p ∉ (overlap m i j k P).map z := by
    intro e
    obtain ⟨q,hq,he⟩ := List.mem_map.mp e
    have eq := points_eq r.points (hs.subset hq) hp he
    exact h (eq ▸ hq)
  apply affine_smooth big (r.full k hk) (r.line k hk) (r.full i hi)
    (r.distinct k hk i hi hk') _ (List.nodup_cons.mpr ⟨hx,(hs.map z).nodup r.points⟩)
    (by simpa using h8) _ hu hz
  intro q hq
  obtain ⟨a,_,b⟩ := r.common_zeros hi hj hk q hq
  exact ⟨b,a⟩

#print axioms Rows.pencil
#print axioms Rows.smooth_closed
end Matrix

end OrchardPlane
