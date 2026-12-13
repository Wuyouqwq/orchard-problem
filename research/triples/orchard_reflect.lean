import triples.orchard_losses

/- The group may be infinite. Three partial reflections suffice for
   a finite set of allowed completions to become a closed coset. -/
namespace OrchardReflect
open OrchardLosses
set_option maxHeartbeats 1600000

variable {G : Type} [Lean.Grind.IntModule G] [DecidableEq G]

def R (κ a x : G) := κ-a-x

def loss (A : List G) (f : G → G) :=
  row (fun x => decide (f x ∉ A)) A

def failures (A : List G) (κ a : G) := loss A (R κ a)

omit [Lean.Grind.IntModule G] in
theorem comp {A : List G} (ha : A.Nodup) (f g : G → G)
    (hi : ∀ x y, f x = f y → x = y) :
    loss A (g ∘ f) ≤ loss A f + loss A g := by
  let V := A.filter (fun x => decide (f x ∈ A))
  let W := A.filter (fun x => !decide (f x ∈ A))
  have hp : (V ++ W).Perm A := List.filter_append_perm _ _
  have hn : V.Nodup := List.Nodup.sublist List.filter_sublist ha
  have hsub : V.map f ⊆ A := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact of_decide_eq_true (List.mem_filter.mp hz).2
  have hr := row_le (image_nodup V f hi hn) hsub (fun x => decide (g x ∉ A))
  unfold row at hr
  rw [List.filter_map, List.length_map] at hr
  have hf : loss A f = (W.length : Int) := by simp [loss, row, W]
  have hx := (hp.filter (fun x => decide ((g ∘ f) x ∉ A))).length_eq
  rw [List.filter_append, List.length_append] at hx
  have hw := List.length_filter_le (fun x => decide ((g ∘ f) x ∉ A)) W
  rw [hf]
  unfold loss row
  simp only [Function.comp_def] at *
  omega

theorem three {A : List G} (ha : A.Nodup) (κ a b c : G) :
    failures A κ (a-b+c) ≤ failures A κ a + failures A κ b + failures A κ c := by
  have hab := comp ha (R κ a) (R κ b) (by unfold R; intros; grind)
  have hc := comp ha (R κ b ∘ R κ a) (R κ c) (by simp only [Function.comp_def, R]; intros; grind)
  have he : R κ c ∘ (R κ b ∘ R κ a) = R κ (a-b+c) := by
    funext x
    simp only [Function.comp_def, R]
    grind
  rw [he] at hc
  unfold failures
  omega

/-- Duplicates do not matter for support. No finite ambient group is assumed. -/
def hull (A : List G) (κ : G) := A.flatMap (fun x => A.map (R κ x))

omit [DecidableEq G] in
theorem mem {A : List G} {κ z : G} :
    z ∈ hull A κ ↔ ∃ x ∈ A, ∃ y ∈ A, κ-x-y=z := by
  simp [hull, R]

theorem present {A : List G} {κ z : G} (h : failures A κ z < (A.length : Int)) :
    z ∈ hull A κ := by
  apply Classical.byContradiction
  intro hn
  have ha : A.filter (fun x => decide (R κ z x ∉ A)) = A := by
    apply List.filter_eq_self.mpr
    intro x hx
    simp only [decide_eq_true_eq]
    intro he
    exact hn (mem.mpr ⟨x, hx, R κ z x, he, by unfold R; grind⟩)
  unfold failures loss row at h
  rw [ha] at h
  omega

/-- Each original pivot acts as an involution of the entire support. -/
theorem preserve {A : List G} {κ : G} {d : Int} (ha : A.Nodup)
    (hs : ∀ x ∈ A, failures A κ x ≤ d) (hd : 3*d < (A.length : Int))
    {x z : G} (hx : x ∈ A) (hz : z ∈ hull A κ) : R κ x z ∈ hull A κ := by
  obtain ⟨a,ha',b,hb,h⟩ := mem.mp hz
  rw [show R κ x z = a-x+b by unfold R; grind]
  apply present
  have ht := three ha κ a x b
  have h₁ := hs a ha'
  have h₂ := hs x hx
  have h₃ := hs b hb
  omega

omit [DecidableEq G] in
theorem full {A : List G} {κ : G}
    (hp : ∀ {x z : G}, x ∈ A → z ∈ hull A κ → R κ x z ∈ hull A κ)
    {x z : G} (hx : x ∈ hull A κ) (hz : z ∈ hull A κ) : R κ x z ∈ hull A κ := by
  obtain ⟨a,ha,_,_,_⟩ := mem.mp hx
  obtain ⟨b,hb,c,hc,e⟩ := mem.mp (hp ha hx)
  have h := hp hb (hp ha (hp hc hz))
  rw [show R κ b (R κ a (R κ c z)) = R κ x z by unfold R at *; grind] at h
  exact h

theorem closed {A : List G} {κ : G} {d : Int} (ha : A.Nodup)
    (hs : ∀ x ∈ A, failures A κ x ≤ d) (hd : 3*d < (A.length : Int)) :
    A ⊆ hull A κ ∧
    (∀ x ∈ hull A κ, ∀ z ∈ hull A κ, κ-x-z ∈ hull A κ) ∧
    (∀ x ∈ hull A κ, ∀ y ∈ hull A κ, ∀ z ∈ hull A κ, x-y+z ∈ hull A κ) := by
  have h := @full G _ A κ (fun {_ _} hx hz => preserve ha hs hd hx hz)
  refine ⟨?_, fun _ hx _ hz => h hx hz, ?_⟩
  · intro x hx
    have hf := hs x hx
    exact present (by omega)
  · intro x hx y hy z hz
    have hf := h (h hx hz) hy
    rw [show R κ (R κ x z) y = x-y+z by unfold R; grind] at hf
    exact hf

#print axioms OrchardReflect.three
#print axioms OrchardReflect.closed
end OrchardReflect
