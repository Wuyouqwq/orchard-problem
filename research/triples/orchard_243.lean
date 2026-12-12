import triples.orchard_246

namespace OrchardScale
open OrchardRange (cyclic_count)

/-- Use the separate bound for a costly class through 245.
    Every size at least 246 keeps the preceding alternatives. -/
theorem exclude_from_243 (n : Int) (hn : 243 ≤ n) : ¬ Input n := by
  by_cases old : 246 ≤ n
  · exact exclude_from_246 _ old
  unfold Input
  rw [ite_eq_left (by omega)]
  exact first_exclusion _ (by omega) (by omega)

theorem conditional_upper_243 (n triples : Int) (hn : 243 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_243 n hn (reduction h))

theorem conditional_maximum_243 (n answer witness : Int) (hn : 243 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_243 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardScale.exclude_from_243
#print axioms OrchardScale.conditional_upper_243
#print axioms OrchardScale.conditional_maximum_243
