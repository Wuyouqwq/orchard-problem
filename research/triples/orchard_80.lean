import triples.orchard_90
import triples.orchard_curve_bill

/- The geometry, character argument, finite label costs and local
   price inequalities are external inputs. The range starting at 90
   is used with no change to its reduction. -/
namespace OrchardScale
open OrchardRange (cyclic_count)

def Input80 (n : Int) : Prop :=
  if 90 ≤ n then Input90 n
  else OrchardSmooth.Entire n ∨ OrchardQuarter.Near n ∨
    OrchardFibre.Input n ∨ OrchardCurve.Input n

theorem exclude_from_80 (n : Int) (hn : 80 ≤ n) : ¬ Input80 n := by
  unfold Input80
  split
  · exact exclude_from_90 _ (by omega)
  rintro (h|h|h|h)
  · exact OrchardSmooth.entire n (by omega) h
  · exact OrchardQuarter.discard n h
  · exact OrchardFibre.exclude n hn (by omega) h
  · exact OrchardCurve.exclude n (show OrchardCurve.first ≤ n from hn) (by omega) h

theorem conditional_upper_80 (n triples : Int) (hn : 80 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input80 n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_80 n hn (reduction h))

theorem conditional_maximum_80 (n answer witness : Int) (hn : 80 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input80 n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_80 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardScale.exclude_from_80
#print axioms OrchardScale.conditional_upper_80
#print axioms OrchardScale.conditional_maximum_80
