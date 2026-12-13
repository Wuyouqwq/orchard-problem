import triples.orchard_80
import triples.orchard_path_scan

/- Real geometry, the angular argument, finite class costs and local
   price inequalities are external inputs. The range starting at 80
   is used with no change to its reduction. -/
namespace OrchardScale
open OrchardRange (cyclic_count)

def Input75 (n : Int) : Prop :=
  if 80 ≤ n then Input80 n
  else OrchardSmooth.Entire n ∨ OrchardQuarter.Near n ∨
    OrchardPath.Input n

theorem exclude_from_75 (n : Int) (hn : 75 ≤ n) : ¬ Input75 n := by
  unfold Input75
  split
  · exact exclude_from_80 _ (by omega)
  rintro (h|h|h)
  · exact OrchardSmooth.entire n (by omega) h
  · exact OrchardQuarter.discard n h
  · exact OrchardPath.exclude n hn (by omega) h

theorem conditional_upper_75 (n triples : Int) (hn : 75 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input75 n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_75 n hn (reduction h))

theorem conditional_maximum_75 (n answer witness : Int) (hn : 75 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input75 n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_75 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardScale.exclude_from_75
#print axioms OrchardScale.conditional_upper_75
#print axioms OrchardScale.conditional_maximum_75
