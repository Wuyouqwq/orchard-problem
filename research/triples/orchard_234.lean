import triples.orchard_237

namespace OrchardScale
open OrchardRange (cyclic_count)

/-- The same alternatives use the shorter rejection prices at 234..236. -/
abbrev Input234 := Input237

theorem exclude_from_234 (n : Int) (hn : 234 ≤ n) : ¬ Input234 n := by
  by_cases old : 237 ≤ n
  · exact exclude_from_237 _ old
  rintro (h|⟨hi,h⟩)
  case inr => exact OrchardDiagonal.exclude_large n (by omega) hi h
  unfold Input at h
  rw [ite_eq_left (by omega)] at h
  exact first_exclusion n (by omega) (by omega) h

theorem conditional_upper_234 (n triples : Int) (hn : 234 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input234 n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_234 n hn (reduction h))

theorem conditional_maximum_234 (n answer witness : Int) (hn : 234 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input234 n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_234 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardScale.exclude_from_234
#print axioms OrchardScale.conditional_upper_234
#print axioms OrchardScale.conditional_maximum_234
