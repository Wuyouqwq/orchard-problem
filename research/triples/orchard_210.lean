import triples.orchard_flanks
import triples.orchard_213
import triples.orchard_peak

namespace OrchardScale
open OrchardRange (cyclic_count)

/-- Use the far edge at a multiple failure and the shorter
    translation gap for smooth populations from 157. -/
def Input210 (n : Int) : Prop :=
  if 213 ≤ n then Input213 n
  else First n ∨ OrchardSmooth.Other n ∨ OrchardPeak.Large n

theorem exclude_from_210 (n : Int) (hn : 210 ≤ n) : ¬ Input210 n := by
  unfold Input210
  split
  · exact exclude_from_213 _ (by omega)
  rintro (h|h|h)
  · exact first_exclusion n hn (by omega) h
  · exact OrchardSmooth.exclude n (by omega) h
  · exact OrchardPeak.exclude_large n hn (by omega) h

theorem conditional_upper_210 (n triples : Int) (hn : 210 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input210 n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_210 n hn (reduction h))

theorem conditional_maximum_210 (n answer witness : Int) (hn : 210 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input210 n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_210 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardScale.exclude_from_210
#print axioms OrchardScale.conditional_upper_210
#print axioms OrchardScale.conditional_maximum_210
