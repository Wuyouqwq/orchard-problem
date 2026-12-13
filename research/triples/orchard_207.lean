import triples.orchard_210
import triples.orchard_slice
import triples.orchard_sharp

namespace OrchardSlice
open OrchardChains (active band)
open OrchardIncidence (Bills)

def First (n : Int) : Prop :=
  ∃ A x : Int, 0 ≤ A ∧ A ≤ 130 ∧ 33 ≤ x ∧ x ≤ 160 ∧
    if 120 ≤ A ∧ x ≤ 42 then OrchardTrade.Direct n A
    else Bills (max n 208) (fun ps b =>
      ∃ q ∈ boxes, active q (key A) 208 209 = true ∧
        q.loX ≤ x ∧ x ≤ q.hiX ∧ payable q = true ∧
        ∃ r ∈ (net q).parts, ps = OrchardMesh.adjusted r ∧ b = band (net q) r)

theorem first_exclusion (n : Int) (hl : 207 ≤ n) (hu : n ≤ 209) : ¬ First n := by
  rintro ⟨A,x,_,ha,hx,hy,hs⟩
  split at hs
  · rename_i h
    exact OrchardTrade.exclude hl hu h.1 ha hs
  · rename_i h
    obtain ⟨T,c,ht,hc,hq⟩ := OrchardIncidence.paid hs
    obtain ⟨q,hb,active',lo,hi,hr,hlast,hp⟩ := place A x ha hx hy h
    exact inconsistent q (max n 208) T c hb (by omega) (by omega) hc ht
      (fun r hmem => hq _ _ ⟨q,hb,active',lo,hi,hp,r,hmem,rfl,rfl⟩)

end OrchardSlice

namespace OrchardScale
open OrchardRange (cyclic_count)

/-- Conditional on the geometric reduction. A large nonuniform curve
    is treated from size 131, including the price-24 support estimate. -/
def Input207 (n : Int) : Prop :=
  if 210 ≤ n then Input210 n
  else OrchardSlice.First n ∨ OrchardSmooth.Other n ∨ OrchardSharp.Large n

theorem exclude_from_207 (n : Int) (hn : 207 ≤ n) : ¬ Input207 n := by
  unfold Input207
  split
  · exact exclude_from_210 _ (by omega)
  rintro (h|h|h)
  · exact OrchardSlice.first_exclusion n hn (by omega) h
  · exact OrchardSmooth.exclude n (by omega) h
  · exact OrchardSharp.exclude_large n hn (by omega) h

theorem conditional_upper_207 (n triples : Int) (hn : 207 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input207 n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_207 n hn (reduction h))

theorem conditional_maximum_207 (n answer witness : Int) (hn : 207 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input207 n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_207 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardSlice.first_exclusion
#print axioms OrchardScale.exclude_from_207
#print axioms OrchardScale.conditional_upper_207
#print axioms OrchardScale.conditional_maximum_207
