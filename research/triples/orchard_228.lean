import triples.orchard_231
import triples.orchard_branches

namespace OrchardScale
open OrchardRange (cyclic_count)

/-- Keep the previous alternatives and include the all-smooth,
    uniform and earlier large-cubic witnesses in the common entry. -/
def Input228 (n : Int) := Input231 n ∨ OrchardSmooth.Other n

theorem exclude_from_228 (n : Int) (hn : 228 ≤ n) : ¬ Input228 n := by
  rintro (first|remaining)
  case inr => exact OrchardSmooth.exclude n (by omega) remaining
  by_cases old : 231 ≤ n
  · exact exclude_from_231 _ old first
  rcases first with h|⟨hi,h⟩
  case inr => exact OrchardDiagonal.exclude_large n (by omega) hi h
  unfold Input at h
  rw [ite_eq_left (by omega)] at h
  exact first_exclusion n (by omega) (by omega) h

theorem conditional_upper_228 (n triples : Int) (hn : 228 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input228 n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_228 n hn (reduction h))

theorem conditional_maximum_228 (n answer witness : Int) (hn : 228 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input228 n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_228 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardScale.exclude_from_228
#print axioms OrchardScale.conditional_upper_228
#print axioms OrchardScale.conditional_maximum_228
