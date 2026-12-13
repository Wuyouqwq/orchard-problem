import triples.orchard_120
import triples.orchard_close_bill

/- Only the new interval 90..119 uses sector completion.
   The real-plane reduction and the finite price and label checks are
   assumptions. At 120 the previous implication applies unchanged. -/
namespace OrchardScale
open OrchardRange (cyclic_count)

def Input90 (n : Int) : Prop :=
  if 120 ≤ n then Input120 n
  else OrchardSmooth.Entire n ∨ OrchardQuarter.Near n ∨ OrchardClose.Input n

theorem exclude_from_90 (n : Int) (hn : 90 ≤ n) : ¬ Input90 n := by
  unfold Input90
  split
  · exact exclude_from_120 _ (by omega)
  rintro (h|h|h)
  · exact OrchardSmooth.entire n (by omega) h
  · exact OrchardQuarter.discard n h
  · exact OrchardClose.exclude n (show OrchardClose.first ≤ n from hn) (by omega) h

theorem conditional_upper_90 (n triples : Int) (hn : 90 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input90 n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_90 n hn (reduction h))

theorem conditional_maximum_90 (n answer witness : Int) (hn : 90 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input90 n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_90 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardScale.exclude_from_90
#print axioms OrchardScale.conditional_upper_90
#print axioms OrchardScale.conditional_maximum_90
