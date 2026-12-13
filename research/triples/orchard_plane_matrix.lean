import triples.orchard_eight
import triples.orchard_incidence

/- The geometric input no longer postulates the pair bound. A row may
   select only a subset of the original points of its curve. -/
namespace OrchardPlane
open Lean.Grind
open OrchardLosses (total)
open OrchardIncidence (Matrix Certificate)
variable {K α β : Type} [Field K]
variable {C : List α} {P : List β} {a : α → Int} {m : α → β → Int}
variable {F : α → Form K} {z : β → Pt K}

structure Rows (C : List α) (P : List β) (a : α → Int)
    (m : α → β → Int) (F : α → Form K) (z : β → Pt K) : Prop where
  labels : C.Nodup
  points : (P.map z).Nodup
  full : ∀ i ∈ C, (F i).full
  line : ∀ i ∈ C, (F i).noLine
  distinct : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → differentForms (F i) (F j)
  size : ∀ i ∈ C, total P (m i) = a i
  binary : ∀ i ∈ C, ∀ p ∈ P, m i p = 0 ∨ m i p = 1
  selected : ∀ i ∈ C, ∀ p ∈ P, m i p = 1 → (F i).value (z p).1 (z p).2 = 0

def common (u v : β → Int) (p : β) := decide (u p = 1 ∧ v p = 1)

theorem intersection_size (P : List β) (u v : β → Int)
    (hu : ∀ p ∈ P, u p = 0 ∨ u p = 1)
    (hv : ∀ p ∈ P, v p = 0 ∨ v p = 1) :
    total P (fun p => u p * v p) = ((P.filter (common u v)).length : Int) := by
  induction P with
  | nil => simp [total]
  | cons p ps ih =>
    have hu' := hu p (by simp)
    have hv' := hv p (by simp)
    have ht := ih (fun q hq => hu q (by simp [hq])) (fun q hq => hv q (by simp [hq]))
    rw [OrchardIncidence.cons_sum,ht,List.filter_cons]
    rcases hu' with h|h <;> rcases hv' with k|k <;> simp [common,h,k] <;> omega

theorem Rows.inter (R : Rows C P a m F z) (big : Many K)
    {i j : α} (hi : i ∈ C) (hj : j ∈ C) (hne : i ≠ j) :
    total P (fun p => m i p * m j p) ≤ 9 := by
  let S := P.filter (common (m i) (m j))
  have hs : S.Sublist P := List.filter_sublist
  have hh := affine_nine big (R.full i hi) (R.line i hi) (R.full j hj)
      (R.distinct i hi j hj hne) (S.map z) ((hs.map z).nodup R.points) (by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hp',ok⟩ := List.mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := _root_.of_decide_eq_true ok
    exact ⟨R.selected i hi p hp' h₁,R.selected j hj p hp' h₂⟩)
  rw [List.length_map] at hh
  rw [intersection_size P _ _ (R.binary i hi) (R.binary j hj)]
  unfold S at hh
  omega

theorem Rows.matrix (R : Rows C P a m F z) (big : Many K) : Matrix C P a m :=
  ⟨R.labels,R.size,R.binary,fun _ hi _ hj hne => R.inter big hi hj hne⟩

theorem Rows.weighted (R : Rows C P a m F z) (big : Many K)
    (ha : ∀ i ∈ C, 9 < a i) {n : Int} (hn : (P.length : Int) ≤ n) :
    ∃ (w : α → Int) (c T : Int), Certificate C a w n c T :=
  OrchardIncidence.certificate (R.matrix big) ha hn

def overlap (m : α → β → Int) (i j k : α) (P : List β) :=
  P.filter (fun p => decide (m i p = 1 ∧ m j p = 1 ∧ m k p = 1))

/-- With partial rows the conclusion is geometric membership. -/
theorem Rows.ninth (R : Rows C P a m F z) (big : Many K)
    {i j k : α} (hi : i ∈ C) (hj : j ∈ C) (hk : k ∈ C) (hne : i ≠ j)
    (h8 : 8 ≤ (overlap m i j k P).length)
    {p : β} (hp : p ∈ P) (h₁ : m i p = 1) (h₂ : m j p = 1) :
    (F k).value (z p).1 (z p).2 = 0 := by
  let S := overlap m i j k P
  have hs : S.Sublist P := List.filter_sublist
  have hon : ∀ q ∈ S.map z, (F i).value q.1 q.2 = 0 ∧
      (F j).value q.1 q.2 = 0 ∧ (F k).value q.1 q.2 = 0 := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hr',ok⟩ := List.mem_filter.mp hr
    obtain ⟨e,f,g⟩ := _root_.of_decide_eq_true ok
    exact ⟨R.selected i hi r hr' e,R.selected j hj r hr' f,R.selected k hk r hr' g⟩
  by_cases h : z p ∈ S.map z
  · exact (hon _ h).2.2
  exact affine_eight big (R.full i hi) (R.line i hi) (R.full j hj) (R.full k hk)
    (R.distinct i hi j hj hne) (z p) (S.map z)
    (List.nodup_cons.mpr ⟨h,(hs.map z).nodup R.points⟩)
    (by rw [List.length_map]; exact h8) hon (R.selected i hi p hp h₁) (R.selected j hj p hp h₂)

theorem Rows.closed (R : Rows C P a m F z) (big : Many K)
    {i j k : α} (hi : i ∈ C) (hj : j ∈ C) (hk : k ∈ C) (hne : i ≠ j)
    (h8 : 8 ≤ (overlap m i j k P).length)
    (complete : ∀ p ∈ P, (F k).value (z p).1 (z p).2 = 0 → m k p = 1)
    {p : β} (hp : p ∈ P) (h₁ : m i p = 1) (h₂ : m j p = 1) : m k p = 1 :=
  complete p hp (R.ninth big hi hj hk hne h8 hp h₁ h₂)

#print axioms Rows.inter
#print axioms Rows.matrix
#print axioms Rows.weighted
#print axioms Rows.ninth
#print axioms Rows.closed
section Ordered
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem many_ordered : Many K := by
  have aux (a : K) (n : Nat) :
      ∃ xs : List K, xs.Nodup ∧ (∀ x ∈ xs, a < x) ∧ n < xs.length := by
    induction n generalizing a with
    | zero =>
      refine ⟨[a+1], by simp, ?_, by simp⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      grind
    | succ n ih =>
      obtain ⟨xs,hn,ht,hl⟩ := ih (a+1)
      have he : a+1 ∉ xs := by intro h; have := ht (a+1) h; grind
      refine ⟨(a+1)::xs,List.nodup_cons.mpr ⟨he,hn⟩,?_,by simp; omega⟩
      intro x hx
      rcases List.mem_cons.mp hx with h|h
      · grind
      · have := ht x h
        grind
  intro a n
  obtain ⟨xs,hd,ht,hl⟩ := aux a n
  exact ⟨xs,hd,fun h => by have := ht a h; grind,hl⟩

theorem Rows.ordered_matrix (R : Rows C P a m F z) : Matrix C P a m :=
  R.matrix many_ordered

theorem Rows.ordered_certificate (R : Rows C P a m F z)
    (ha : ∀ i ∈ C, 9 < a i) {n : Int} (hn : (P.length : Int) ≤ n) :
    ∃ (w : α → Int) (c T : Int), Certificate C a w n c T :=
  R.weighted many_ordered ha hn

#print axioms many_ordered
#print axioms Rows.ordered_matrix
#print axioms Rows.ordered_certificate
end Ordered

end OrchardPlane
