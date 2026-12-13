import triples.orchard_225
import triples.orchard_peak

namespace OrchardScale
open OrchardRange (cyclic_count)

/-- The new sizes use the variable loss gap, the mixed pivot bound
    and the same uniform and entirely smooth alternatives. -/
def Input222 (n : Int) : Prop :=
  if 225 ≤ n then Input225 n
  else First n ∨ OrchardSmooth.Other n ∨ OrchardPeak.Large n

theorem exclude_from_222 (n : Int) (hn : 222 ≤ n) : ¬ Input222 n := by
  unfold Input222
  split
  · exact exclude_from_225 _ (by omega)
  rintro (h|h|h)
  · exact first_exclusion n (by omega) (by omega) h
  · exact OrchardSmooth.exclude n (by omega) h
  · exact OrchardPeak.exclude_large n (by omega) (by omega) h

theorem conditional_upper_222 (n triples : Int) (hn : 222 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input222 n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_222 n hn (reduction h))

theorem conditional_maximum_222 (n answer witness : Int) (hn : 222 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input222 n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_222 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardScale.exclude_from_222
#print axioms OrchardScale.conditional_upper_222
#print axioms OrchardScale.conditional_maximum_222
