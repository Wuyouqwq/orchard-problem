import triples.orchard_258

namespace OrchardScale
open OrchardRange (cyclic_count)

/-- The same incidence and cost alternatives as at 258, with the
    appropriate reference frame for the actual size. -/
theorem exclude_from_255 (n : Int) (hn : 255 ≤ n) : ¬ Input n := by
  by_cases old : 258 ≤ n
  · exact exclude_from_258 _ old
  unfold Input
  rw [ite_eq_left (by omega)]
  exact first_exclusion _ (by omega) (by omega)

theorem conditional_upper_255 (n triples : Int) (hn : 255 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_255 n hn (reduction h))

theorem conditional_maximum_255 (n answer witness : Int) (hn : 255 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_255 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardScale.exclude_from_255
#print axioms OrchardScale.conditional_upper_255
#print axioms OrchardScale.conditional_maximum_255
