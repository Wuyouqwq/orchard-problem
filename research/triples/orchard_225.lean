import triples.orchard_228
import triples.orchard_peak

namespace OrchardScale
open OrchardRange (cyclic_count)

/-- The old large-cubic test starts at 228. For the three new
    sizes use the folded comparison, with the same smooth alternatives. -/
def Input225 (n : Int) : Prop :=
  if 228 ≤ n then Input228 n
  else First n ∨ OrchardSmooth.Other n ∨ OrchardPeak.Large n

theorem exclude_from_225 (n : Int) (hn : 225 ≤ n) : ¬ Input225 n := by
  unfold Input225
  split
  · exact exclude_from_228 _ (by omega)
  rintro (h|h|h)
  · exact first_exclusion n (by omega) (by omega) h
  · exact OrchardSmooth.exclude n (by omega) h
  · exact OrchardPeak.exclude_large n (by omega) (by omega) h

theorem conditional_upper_225 (n triples : Int) (hn : 225 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input225 n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_225 n hn (reduction h))

theorem conditional_maximum_225 (n answer witness : Int) (hn : 225 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input225 n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_225 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardScale.exclude_from_225
#print axioms OrchardScale.conditional_upper_225
#print axioms OrchardScale.conditional_maximum_225
