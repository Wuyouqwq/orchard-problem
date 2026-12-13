import triples.orchard_fan_bill

namespace OrchardFan
open OrchardRange (Certified SumsFor no_sums_for reach_bound)
open OrchardIncidence (certificate sums)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

theorem slice {b : Block} {s : Slice}
    (hb : b.low=0 ∨ (18 ≤ b.low ∧ 9*b.last < b.low*b.low))
    (hs : goodRow b s = true) : Certified (profiles s) (band b s) := by
  obtain ⟨h,hz⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨_,_,hd,hg⟩ := of_decide_eq_true h
  constructor
  · refine ⟨?_,hg,?_⟩
    · change 0 < OrchardRange.need (band b s) b.last
      rw [demand]; omega
    · change b.low=0 ∨ 9 < b.low
      omega
  intro a ha
  obtain ⟨z,hm,rfl⟩ := List.mem_map.mp ha
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hz z hm)
  have := of_decide_eq_true h₁
  exact ⟨by change 0 < z.1-9; omega,h₂⟩

theorem conflict {b : Block} {T c : Int} (hc : 0 < c)
    (hs : ∀ s ∈ b.rows, Certified (profiles s) (band b s) ∧
      SumsFor (profiles s) b.last T c (band b s))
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

theorem exclude (n : Int) (hl : 120 ≤ n) (hu : n ≤ 179) : ¬ Input n := by
  rintro ⟨m,F,stock,L,h₀,h₁,hv,h⟩
  obtain ⟨b,hb,hn,hm⟩ := locate hl hu h₀ h₁
  obtain ⟨ha,hj⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp certified b hb)
  obtain ⟨hh,hr⟩ := Bool.and_eq_true_iff.mp ha
  have hlow := of_decide_eq_true hh
  obtain ⟨_,he⟩ := of_decide_eq_true hn
  obtain ⟨w,c,T,hc⟩ := certificate F.matrix F.large (Int.le_trans F.size he)
  apply conflict (b:=b) (T:=T) hc.scale _ b.rows (fun _ hi => hi) 0 hj
  · rw [Int.zero_mul]; exact hc.nn
  intro s hs
  have hrow := List.all_eq_true.mp hr s hs
  exact ⟨slice hlow hrow, sums hc
    (bill (enough_for hb hn hs) hrow hv hm hlow (h b hb hn hm s hs))⟩

end OrchardFan
#print axioms OrchardFan.exclude
