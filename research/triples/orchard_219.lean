import triples.orchard_flanks
import triples.orchard_222
import triples.orchard_peak

namespace OrchardScale
open OrchardRange (cyclic_count)

/-- The ordinary triangle forces a double flag. Apply the adjusted
    prices with the joint, folded and uniform alternatives. -/
def Input219 (n : Int) : Prop :=
  if 222 ≤ n then Input222 n
  else First n ∨ OrchardSmooth.Other n ∨ OrchardPeak.Large n

theorem exclude_from_219 (n : Int) (hn : 219 ≤ n) : ¬ Input219 n := by
  unfold Input219
  split
  · exact exclude_from_222 _ (by omega)
  rintro (h|h|h)
  · exact first_exclusion n (by omega) (by omega) h
  · exact OrchardSmooth.exclude n (by omega) h
  · exact OrchardPeak.exclude_large n (by omega) (by omega) h

theorem conditional_upper_219 (n triples : Int) (hn : 219 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input219 n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_219 n hn (reduction h))

theorem conditional_maximum_219 (n answer witness : Int) (hn : 219 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input219 n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_219 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardScale.exclude_from_219
#print axioms OrchardScale.conditional_upper_219
#print axioms OrchardScale.conditional_maximum_219
