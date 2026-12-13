import Std

/- A small polynomial-function interface over a field. No choice of a
   polynomial representation or of a complex embedding is needed. -/
namespace OrchardPlane
open Lean.Grind

variable {K : Type} [Field K]

/-- A bound on degree via division of differences by x-a. Evaluating
    at a=0 in each step gives the usual Horner representation. -/
def Deg : Nat → (K → K) → Prop
  | 0, f => ∀ x y, f x = f y
  | n+1, f => ∀ a, ∃ d, Deg n d ∧ ∀ x, f x - f a = (x-a)*d x

variable {m n : Nat} {f g : K → K}

theorem Deg.const (n : Nat) (b : K) : Deg n (fun _ => b) := by
  induction n generalizing b with
  | zero => intro x y; rfl
  | succ n ih =>
    intro a
    exact ⟨_, ih 0, fun x => by grind⟩

theorem Deg.coord : Deg 1 (fun x : K => x) := by
  intro a
  exact ⟨_, Deg.const 0 1, fun x => by grind⟩

theorem Deg.up (hf : Deg n f) : Deg (n+1) f := by
  induction n generalizing f with
  | zero =>
    intro a
    refine ⟨_, Deg.const 0 0, ?_⟩
    intro x
    rw [hf x a]
    grind
  | succ n ih =>
    intro a
    obtain ⟨d, hd, he⟩ := hf a
    exact ⟨d, ih hd, he⟩

theorem Deg.weaken (hf : Deg n f) (h : n ≤ m) : Deg m f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.up

theorem Deg.add (hf : Deg n f) (hg : Deg n g) : Deg n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero =>
    intro x y
    simp only [hf x y, hg x y]
  | succ n ih =>
    intro a
    obtain ⟨u, hu, h₁⟩ := hf a
    obtain ⟨v, hv, h₂⟩ := hg a
    refine ⟨_, ih hu hv, ?_⟩
    intro x
    have := h₁ x
    have := h₂ x
    grind

theorem Deg.sub (hf : Deg n f) (hg : Deg n g) : Deg n (fun x => f x - g x) := by
  induction n generalizing f g with
  | zero =>
    intro x y
    simp only [hf x y, hg x y]
  | succ n ih =>
    intro a
    obtain ⟨u, hu, h₁⟩ := hf a
    obtain ⟨v, hv, h₂⟩ := hg a
    refine ⟨_, ih hu hv, ?_⟩
    intro x
    have := h₁ x
    have := h₂ x
    grind

theorem Deg.scale (hf : Deg n f) (b : K) : Deg n (fun x => b * f x) := by
  induction n generalizing f with
  | zero => intro x y; simp only [hf x y]
  | succ n ih =>
    intro a
    obtain ⟨u, hu, he⟩ := hf a
    refine ⟨_, ih hu, ?_⟩
    intro x
    have := he x
    grind

theorem Deg.mul (hf : Deg n f) (hg : Deg m g) : Deg (n+m) (fun x => f x * g x) := by
  induction n generalizing f with
  | zero =>
    rw [Nat.zero_add, show (fun x => f x * g x) = (fun x => f 0 * g x) by
      funext x; rw [hf x 0]]
    exact hg.scale _
  | succ n ih =>
    rw [Nat.succ_add]
    intro a
    obtain ⟨u, hu, h₁⟩ := hf a
    have hg' : Deg (n + m + 1) g := hg.weaken (by omega)
    obtain ⟨v,hv,h₃⟩ := hg' a
    refine ⟨_, (ih hu).add (hv.scale (f a)), ?_⟩
    intro x
    have := h₁ x
    have := h₃ x
    grind

theorem Deg.root_count (hf : Deg n f) (xs : List K) (nd : xs.Nodup)
    (hz : ∀ x ∈ xs, f x = 0) (hnz : ∃ y, f y ≠ 0) : xs.length ≤ n := by
  induction n generalizing f xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons a xs =>
      obtain ⟨t, ht⟩ := hnz
      exact False.elim (ht ((hf t a).trans (hz a (by simp))))
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons a xs =>
      obtain ⟨u,hu,he⟩ := hf a
      have ha := hz a (by simp)
      obtain ⟨hna,hn⟩ := List.nodup_cons.mp nd
      have hz' : ∀ x ∈ xs, u x = 0 := by
        intro x hx
        have hx' := hz x (by simp [hx])
        have ne : x ≠ a := by intro h; subst x; exact hna hx
        have := he x
        grind
      obtain ⟨y,hy⟩ := hnz
      have hne : u y ≠ 0 := by have := he y; grind
      exact Nat.succ_le_succ (ih hu xs hn hz' ⟨y,hne⟩)

theorem Deg.many (hf : Deg n f) (xs : List K) (nd : xs.Nodup)
    (hz : ∀ x ∈ xs, f x = 0) (hm : n < xs.length) : ∀ y, f y = 0 := by
  intro y
  exact Classical.byContradiction fun h =>
    Nat.not_lt_of_ge (hf.root_count xs nd hz ⟨y,h⟩) hm

#print axioms Deg.mul
#print axioms Deg.root_count
#print axioms Deg.many
end OrchardPlane
