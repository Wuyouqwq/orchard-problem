import triples.orchard_207
import triples.orchard_tile
import triples.orchard_occupancy
import triples.orchard_contact_turn
import triples.orchard_contact_joint

namespace OrchardTile
open OrchardChains (active band)
open OrchardIncidence (Family Bill certificate sums)

def Payments (A n : Int) (rows : List OrchardRange.Profile → OrchardRange.Band → Prop) : Prop :=
  ∃ F : Family n, (A < 76 → OrchardOccupancy.Small F) ∧
    ∀ ps b, rows ps b → Bill F.C F.a ps n b

def First (n : Int) : Prop :=
  ∃ A x : Int, 0 ≤ A ∧ A ≤ 127 ∧ 33 ≤ x ∧ x ≤ 160 ∧
    if 109 ≤ A ∧ x ≤ 42 then
      (if A ≤ 119 then OrchardCompare.First n A else OrchardCompare.Joint n A)
    else Payments A (max n 205) (fun ps b =>
      ∃ q ∈ boxes, active q (key A) 205 206 = true ∧
        q.loX ≤ x ∧ x ≤ q.hiX ∧ payable q = true ∧
        ∃ r ∈ (net q).parts, ps = OrchardMesh.adjusted r ∧ b = band (net q) r)

theorem first_exclusion (n : Int) (hl : 204 ≤ n) (hu : n ≤ 206) : ¬ First n := by
  rintro ⟨A,x,_,ha,hx,hy,hs⟩
  split at hs
  · rename_i h
    split at hs
    · exact OrchardCompare.first hl hu h.1 (by omega) hs
    · exact OrchardCompare.exclude hl hu (by omega) ha hs
  · rename_i h
    obtain ⟨F,hf,hq⟩ := hs
    obtain ⟨w,c,T,hw⟩ := certificate F.matrix F.large F.size
    obtain ⟨q,hb,active',lo,hi,hr,hlast,hp⟩ := place A x ha hx hy h
    have ht : initial q*c ≤ T := by
      unfold initial
      split
      · rename_i hz
        have sm : A < 76 := by
          have ht := hp
          unfold payable at ht
          rw [ite_eq_left hz] at ht
          have := of_decide_eq_true (Bool.and_eq_true_iff.mp
            (Bool.and_eq_true_iff.mp ht).2).1
          have hj := of_decide_eq_true active'
          unfold key at hj
          split at hj <;> omega
        exact OrchardOccupancy.start (hf sm) (by omega) hw
      · rw [Int.zero_mul]; exact hw.nn
    exact inconsistent q (max n 205) T c hb (by omega) (by omega) hw.scale ht
      (fun r hmem => sums hw (hq _ _ ⟨q,hb,active',lo,hi,hp,r,hmem,rfl,rfl⟩))

end OrchardTile

namespace OrchardScale
open OrchardRange (cyclic_count)

/-- Conditional on the geometric reduction. A large nonuniform curve
    is treated from size 128, with a common contact class on the two systems. -/
def Input204 (n : Int) : Prop :=
  if 207 ≤ n then Input207 n
  else OrchardTile.First n ∨ OrchardSmooth.Other n ∨ OrchardTurn.Large n

theorem exclude_from_204 (n : Int) (hn : 204 ≤ n) : ¬ Input204 n := by
  unfold Input204
  split
  · exact exclude_from_207 _ (by omega)
  rintro (h|h|h)
  · exact OrchardTile.first_exclusion n hn (by omega) h
  · exact OrchardSmooth.exclude n (by omega) h
  · exact OrchardTurn.exclude_large n hn (by omega) h

theorem conditional_upper_204 (n triples : Int) (hn : 204 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input204 n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_204 n hn (reduction h))

theorem conditional_maximum_204 (n answer witness : Int) (hn : 204 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input204 n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_204 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardTile.first_exclusion
#print axioms OrchardScale.exclude_from_204
#print axioms OrchardScale.conditional_upper_204
#print axioms OrchardScale.conditional_maximum_204
