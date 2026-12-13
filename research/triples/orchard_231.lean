import triples.orchard_234

namespace OrchardScale
open OrchardRange (cyclic_count)

/-- The same alternatives use the exposed corner prices at 231..233. -/
abbrev Input231 := Input234

theorem exclude_from_231 (n : Int) (hn : 231 ≤ n) : ¬ Input231 n := by
  by_cases old : 234 ≤ n
  · exact exclude_from_234 _ old
  rintro (h|⟨hi,h⟩)
  case inr => exact OrchardDiagonal.exclude_large n (by omega) hi h
  unfold Input at h
  rw [ite_eq_left (by omega)] at h
  exact first_exclusion n (by omega) (by omega) h

theorem conditional_upper_231 (n triples : Int) (hn : 231 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input231 n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_231 n hn (reduction h))

theorem conditional_maximum_231 (n answer witness : Int) (hn : 231 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input231 n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_231 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardScale.exclude_from_231
#print axioms OrchardScale.conditional_upper_231
#print axioms OrchardScale.conditional_maximum_231
