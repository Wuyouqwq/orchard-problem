import triples.orchard_240
import triples.orchard_diagonal

namespace OrchardScale
open OrchardRange (cyclic_count)

def Input237 (n : Int) : Prop :=
  Input n ∨ (n ≤ 239 ∧ OrchardDiagonal.Large n)

/-- Use the regular quadrilateral saving through 239.
    Every size at least 240 keeps the preceding alternatives. -/
theorem exclude_from_237 (n : Int) (hn : 237 ≤ n) : ¬ Input237 n := by
  rintro (h|⟨hi,h⟩)
  case inr => exact OrchardDiagonal.exclude_large n (by omega) hi h
  by_cases old : 240 ≤ n
  · exact exclude_from_240 _ old h
  unfold Input at h
  rw [ite_eq_left (by omega)] at h
  exact first_exclusion n (by omega) (by omega) h

theorem conditional_upper_237 (n triples : Int) (hn : 237 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input237 n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_237 n hn (reduction h))

theorem conditional_maximum_237 (n answer witness : Int) (hn : 237 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input237 n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_237 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardScale.exclude_from_237
#print axioms OrchardScale.conditional_upper_237
#print axioms OrchardScale.conditional_maximum_237
