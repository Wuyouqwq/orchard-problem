import triples.orchard_flanks
import triples.orchard_219
import triples.orchard_peak

namespace OrchardScale
open OrchardRange (cyclic_count)

/-- Pay the opposite failed sectors jointly and count the
    shared singleton once. Use the enlarged folded range. -/
def Input216 (n : Int) : Prop :=
  if 219 ≤ n then Input219 n
  else First n ∨ OrchardSmooth.Other n ∨ OrchardPeak.Large n

theorem exclude_from_216 (n : Int) (hn : 216 ≤ n) : ¬ Input216 n := by
  unfold Input216
  split
  · exact exclude_from_219 _ (by omega)
  rintro (h|h|h)
  · exact first_exclusion n (by omega) (by omega) h
  · exact OrchardSmooth.exclude n (by omega) h
  · exact OrchardPeak.exclude_large n (by omega) (by omega) h

theorem conditional_upper_216 (n triples : Int) (hn : 216 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input216 n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_216 n hn (reduction h))

theorem conditional_maximum_216 (n answer witness : Int) (hn : 216 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input216 n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_216 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardScale.exclude_from_216
#print axioms OrchardScale.conditional_upper_216
#print axioms OrchardScale.conditional_maximum_216
