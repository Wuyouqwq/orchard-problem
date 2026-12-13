import Orchard.TerminalOpening

/-!
# Retaining frozen and opening credits with a terminal test

The hypotheses separate the two situations at the opening. For an
intact central sweep the last turn may be dropped. Otherwise its two
neighbouring banks already pay the full opening.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Run System ArrangementRuns gapCost)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S : Finset Point} {p : Point}

namespace Sweep

variable (w : Sweep S p) {E : ℕ → Prop}

theorem frozen_budget_for {b : ℕ} (hp : p ∈ S)
    (hg : ∀ i, i+1 < w.m → E i → Good S (w.A i) ∧ Good S (flip (w.A i) p))
    (hr : ∀ a b : ℕ, a+5 ≤ b → b ≤ w.m → (∀ i, a ≤ i → i+1 < b → E i) →
      ∃ d : Run, d.Valid S p ∧ ∀ i, a ≤ i → i < b → w.block i ⊆ d.partners)
    (hc : 8*(gapCost w.m E + 1) ≤ b) :
    ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card +
        8*massAt S p + 6*(frozenLines S p).card ≤ b + defectDegree S p := by
  obtain ⟨L,hL,hl⟩ := w.short_runs E hp (fun i hi h => (hg i hi h).1) hr
  have := w.frozen_short hp hg
  exact ⟨L,hL,by omega⟩

end Sweep

theorem following_runs (hs : Spans S) (hp : p ∈ S) :
    ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card +
        8*massAt S p + 6*(frozenLines S p).card ≤ followingLoadAt S p + defectDegree S p := by
  by_cases hc : BrokenCenter S p
  · obtain ⟨w,hw⟩ := best_broken following_symmetric hs hc
    exact w.frozen_budget_for (E := fun i => FollowingGate S (w.A i) p (w.L (i+1))) hp
      (fun _ _ h => ⟨h.1,h.2.1⟩) (fun _ _ => w.run_following hs) hw
  obtain ⟨w,hw⟩ := best_terminal following_symmetric (rejects_following hc) hs hp hc
  have hg (i : ℕ) (hi : i+1 < w.m) : Good S (w.A i) ∧ Good S (flip (w.A i) p) := by
    obtain ⟨ha,hm⟩ := w.wall i hi
    exact ⟨by_contra fun h => hc ⟨_,ha,hm,h⟩,
      by_contra fun h => hc ⟨_,flip_chamber hm,flip_side hm,h⟩⟩
  apply w.frozen_budget_for (E := w.terminalOK FollowingGate) hp (fun i hi _ => hg i hi) _ hw
  intro a b hab hb h
  apply w.run_following_end hs hab hb (fun i _ hi => hg i (by omega))
  intro i ha hi
  obtain ⟨hm,hp⟩ := w.wall i (by omega)
  exact (h i ha (by omega) (by omega)).2.2 (ready_intact hc hm hp _)

theorem following_credit (hs : Spans S) :
    ∃ c : ArrangementRuns S, total c.system.pivots Pivot.charge + 6 * (frozenCount S : ℤ) ≤
      (∑ p ∈ S, (followingLoadAt S p : ℤ)) + 2 * (defects S : ℤ) - 8 * (mass S : ℤ) := by
  have hw (p : Point) : ∃ L : List Run, p ∈ S →
      (∀ d ∈ L, d.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card +
        8*massAt S p + 6*(frozenLines S p).card ≤ followingLoadAt S p + defectDegree S p := by
    by_cases hp : p ∈ S
    · obtain ⟨L,hL⟩ := following_runs hs hp
      exact ⟨L,fun _ => hL⟩
    · exact ⟨[],fun h => (hp h).elim⟩
  choose L h using hw
  let c : ArrangementRuns S := ⟨L,fun p hp => (h p hp).1⟩
  refine ⟨c,?_⟩
  have hc : (∑ p ∈ S, ((c.system.pivot p).charge + 6 * ((frozenLines S p).card : ℤ))) ≤
      ∑ p ∈ S, ((followingLoadAt S p : ℤ) + (defectDegree S p : ℤ) - 8 * (massAt S p : ℤ)) := by
    apply sum_le_sum
    intro p hp
    rw [ArrangementRuns.charge]
    have := (h p hp).2
    dsimp only [c]
    omega
  have hd : (∑ p ∈ S, (defectDegree S p : ℤ)) = 2 * (defects S : ℤ) := by
    rw [← Nat.cast_sum,sum_defectDegree,Nat.cast_mul,Nat.cast_ofNat]
  have hm : (∑ p ∈ S, (massAt S p : ℤ)) = (mass S : ℤ) := by
    rw [← Nat.cast_sum,sum_massAt]
  have hf : (∑ p ∈ S, ((frozenLines S p).card : ℤ)) = (frozenCount S : ℤ) := by
    rw [← Nat.cast_sum,frozenCount]
  rw [sum_add_distrib,← mul_sum,hf,sum_sub_distrib,sum_add_distrib,← mul_sum,hd,hm] at hc
  rw [System.total_charge]
  exact hc

end Orchard.Dual

#print axioms Orchard.Dual.Sweep.frozen_budget_for
#print axioms Orchard.Dual.following_runs
#print axioms Orchard.Dual.following_credit
