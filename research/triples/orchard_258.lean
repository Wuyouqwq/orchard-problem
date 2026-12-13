import triples.orchard_scale
import triples.orchard_isolated
import triples.orchard_ranked
import triples.orchard_joint
import triples.orchard_261

namespace OrchardScale
open OrchardRange
open OrchardChains (active band)
open OrchardIncidence (Bills)
set_option maxHeartbeats 8000000

def First (n : Int) : Prop :=
  ∃ A x : Int, 0 ≤ A ∧ A ≤ 160 ∧ 33 ≤ x ∧ x ≤ 160 ∧
    if largest n < A then ∃ O v, Payment n A O v
    else if pivot n ≤ A ∧ x ≤ xend n then
      (if n ≤ 224 then OrchardJoint.Direct n A
       else if n ≤ 227 then OrchardRanked.Direct n A else if n ≤ 245 then Isolated n A else Direct n A) else
      Bills (max n (refN n)) (fun ps b =>
        ∃ q ∈ boxes, active q (key n A) (refN n) (refN n+1) = true ∧
          q.loX ≤ x ∧ x ≤ q.hiX ∧ payable q = true ∧
          ∃ r ∈ (OrchardCredit.net q).parts, ps = OrchardMesh.adjusted r ∧
            b = band (OrchardCredit.net q) r)

theorem first_exclusion (n : Int) (hl : 222 ≤ n) (hu : n ≤ 260) : ¬ First n := by
  rintro ⟨A,x,_,ha,hx,hy,hs⟩
  split at hs
  · obtain ⟨O,v,hc⟩ := hs
    have := reduce_size n A O v hl hu ha (fun _ => hc)
    omega
  have ha' : A ≤ largest n := by omega
  split at hs
  · rename_i h
    have hb := h.1
    unfold pivot at hb
    split at hs
    · exact OrchardJoint.exclusion n A hl (by omega)
        (by rw [ite_eq_left (by omega)] at hb; exact hb)
        (by unfold largest at ha'; rw [ite_eq_left (by omega)] at ha'; exact ha') hs
    split at hs
    · exact OrchardRanked.exclusion n A (by omega) (by omega)
        (by repeat' first | omega | split at hb)
        (by unfold largest at ha'; repeat' first | omega | split at ha') hs
    split at hs
    · exact isolated_exclusion n A (by omega) (by omega) (by repeat' first | omega | split at hb | split)
        (by unfold largest at ha'; repeat' first | omega | split at ha') hs
    · exact direct_exclusion n A (by omega) hu (by repeat' first | omega | split at hb | split) ha' hs
  · rename_i h
    obtain ⟨T,c,ht,hc,hq⟩ := OrchardIncidence.paid hs
    obtain ⟨q,hb,active',lo,hi,hr,hlast,hp⟩ := place n A x hl hu ha' hx hy h
    have hmax : max n (refN n) ≤ refN n+1 := by
      unfold refN
      omega
    exact inconsistent q (max n (refN n)) T c hb (by omega) (by omega) hc ht
      (fun r hmem => hq _ _ ⟨q,hb,active',lo,hi,hp,r,hmem,rfl,rfl⟩)

def Input (n : Int) := if n ≤ 260 then First n else OrchardCredit.Input n

theorem exclude_from_258 (n : Int) (hn : 258 ≤ n) : ¬ Input n := by
  unfold Input
  split
  · exact first_exclusion _ (by omega) (by omega)
  · exact OrchardCredit.exclude_from_261 _ (by omega)

theorem conditional_upper_258 (n triples : Int) (hn : 258 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_258 n hn (reduction h))

theorem conditional_maximum_258 (n answer witness : Int) (hn : 258 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_258 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardScale.exclude_from_258
#print axioms OrchardScale.conditional_upper_258
#print axioms OrchardScale.conditional_maximum_258
