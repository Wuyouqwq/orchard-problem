import triples.orchard_blend_bill
import triples.orchard_blend_check
import triples.orchard_hundred_gap
import triples.orchard_204

namespace OrchardBlend
open OrchardRange (Base Certified SumsFor no_sums_for reach_bound)
open OrchardIncidence (Family certificate sums)
open OrchardNear (belongs)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

theorem slice {b : Block} {s : Slice}
    (hb : b.low=0 ∨ (18 ≤ b.low ∧ 9*b.last < b.low*b.low))
    (hs : goodRow b s = true) :
    Certified (profiles b s) (band b s) := by
  obtain ⟨h,hz⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨_,_,_,hd,_,hg⟩ := of_decide_eq_true h
  constructor
  · refine ⟨?_,hg,?_⟩
    · simp only [OrchardRange.need,band]
      omega
    · change b.low=0 ∨ 9 < b.low
      omega
  intro a ha
  obtain ⟨z,hm,rfl⟩ := List.mem_map.mp ha
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hz z hm)
  have := of_decide_eq_true (Bool.and_eq_true_iff.mp h₁).2
  exact ⟨by change 0 < z.a-9; omega,h₂⟩

theorem conflict {b : Block} {T c : Int} (hc : 0 < c)
    (hs : ∀ s ∈ b.rows, Certified (profiles b s) (band b s) ∧
      SumsFor (profiles b s) b.last T c (band b s))
    (xs : List Slice) (hx : xs ⊆ b.rows) (x : Int) (ht : joined b xs x = true)
    (hl : x*c ≤ T) : False := by
  induction xs generalizing x with
  | nil => simp [joined] at ht
  | cons s xs ih =>
    rw [joined] at ht
    obtain ⟨ht,hr⟩ := Bool.and_eq_true_iff.mp ht
    obtain ⟨h₁,h₂⟩ := hs s (hx List.mem_cons_self)
    have h₃ : (band b s).l*c ≤ T :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_right (of_decide_eq_true ht) (by omega)) hl
    have h₄ : s.hi*c < T := by
      apply Int.lt_of_not_ge
      intro hh
      exact no_sums_for _ _ _ _ h₁ (Int.le_refl _) hc h₃ hh h₂
    rcases Bool.or_eq_true_iff.mp hr with h|h
    · have h₅ : T ≤ s.hi*c := reach_bound _ _ _ _ _ h₁.1 (Int.le_refl _) hc h h₂.1
      omega
    exact ih (fun _ hi => hx (List.mem_cons_of_mem s hi)) s.hi h (Int.le_of_lt h₄)

def First (n : Int) : Prop :=
  ∃ (m : Int) (F : Family n), 0 ≤ m ∧ m ≤ 124 ∧
    ∀ b ∈ blocks, accepts n m b = true → ∀ s ∈ b.rows, Primal F m b s

theorem exclude (n : Int) (hl : 192 ≤ n) (hu : n ≤ 203) : ¬ First n := by
  rintro ⟨m,F,h₀,h₁,h⟩
  obtain ⟨b,hb,ha⟩ := List.any_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp covered n (belongs hl hu)) m (belongs h₀ h₁))
  obtain ⟨hv,hj⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp certified b hb)
  obtain ⟨hh,hv⟩ := Bool.and_eq_true_iff.mp hv
  have hlow := (of_decide_eq_true hh).2
  obtain ⟨hn,hdeal⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨_,he,hm,_⟩ := of_decide_eq_true hn
  obtain ⟨w,c,T,hc⟩ := certificate F.matrix F.large (Int.le_trans F.size he)
  apply conflict (b:=b) (T:=T) hc.scale _ b.rows (fun _ hi => hi) 0 hj
  · rw [Int.zero_mul]; exact hc.nn
  intro s hs
  have hrow := List.all_eq_true.mp hv s hs
  exact ⟨slice hlow hrow, sums hc
    (bill hm hlow (List.all_eq_true.mp hdeal s hs) hrow (h b hb ha s hs))⟩

end OrchardBlend

namespace OrchardScale
open OrchardRange (cyclic_count)

/-- The relation between a real configuration and these counts is
    an input, as are the allocations used in the profile bounds. -/
def Input192 (n : Int) : Prop :=
  if 204 ≤ n then Input204 n
  else OrchardBlend.First n ∨ OrchardSmooth.Other n ∨ OrchardHundred.Large n

theorem exclude_from_192 (n : Int) (hn : 192 ≤ n) : ¬ Input192 n := by
  unfold Input192
  split
  · exact exclude_from_204 _ (by omega)
  rintro (h|h|h)
  · exact OrchardBlend.exclude n hn (by omega) h
  · exact OrchardSmooth.exclude n (by omega) h
  · exact OrchardHundred.exclude_large n hn (by omega) h

theorem conditional_upper_192 (n triples : Int) (hn : 192 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input192 n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_192 n hn (reduction h))

theorem conditional_maximum_192 (n answer witness : Int) (hn : 192 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input192 n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_192 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardBlend.exclude
#print axioms OrchardScale.exclude_from_192
#print axioms OrchardScale.conditional_upper_192
#print axioms OrchardScale.conditional_maximum_192
