import triples.orchard_flanks
import triples.orchard_216
import triples.orchard_peak

namespace OrchardScale
open OrchardRange (cyclic_count)

/-- Force a double beside a failed quadrilateral and retain the
    count of cross pairs in the main cubic budget. -/
def Input213 (n : Int) : Prop :=
  if 216 ≤ n then Input216 n
  else First n ∨ OrchardSmooth.Other n ∨ OrchardPeak.Large n

theorem exclude_from_213 (n : Int) (hn : 213 ≤ n) : ¬ Input213 n := by
  unfold Input213
  split
  · exact exclude_from_216 _ (by omega)
  rintro (h|h|h)
  · exact first_exclusion n (by omega) (by omega) h
  · exact OrchardSmooth.exclude n (by omega) h
  · exact OrchardPeak.exclude_large n (by omega) (by omega) h

theorem conditional_upper_213 (n triples : Int) (hn : 213 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input213 n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_213 n hn (reduction h))

theorem conditional_maximum_213 (n answer witness : Int) (hn : 213 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input213 n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_213 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardScale.exclude_from_213
#print axioms OrchardScale.conditional_upper_213
#print axioms OrchardScale.conditional_maximum_213
