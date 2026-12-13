import triples.orchard_180
import triples.orchard_fan_exclude

/- Only the new interval 120..179 uses the short triangle construction.
   The real-plane reduction and the finite price and label checks are
   assumptions. At 180 the previous implication applies unchanged. -/
namespace OrchardScale
open OrchardRange (cyclic_count)

def Input120 (n : Int) : Prop :=
  if 180 ≤ n then Input180 n
  else OrchardSmooth.Entire n ∨ OrchardQuarter.Near n ∨ OrchardFan.Input n

theorem exclude_from_120 (n : Int) (hn : 120 ≤ n) : ¬ Input120 n := by
  unfold Input120
  split
  · exact exclude_from_180 _ (by omega)
  rintro (h|h|h)
  · exact OrchardSmooth.entire n (by omega) h
  · exact OrchardQuarter.discard n h
  · exact OrchardFan.exclude n hn (by omega) h

theorem conditional_upper_120 (n triples : Int) (hn : 120 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input120 n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_120 n hn (reduction h))

theorem conditional_maximum_120 (n answer witness : Int) (hn : 120 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input120 n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_120 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardScale.exclude_from_120
#print axioms OrchardScale.conditional_upper_120
#print axioms OrchardScale.conditional_maximum_120
