import triples.orchard_192
import triples.orchard_five_exclude
import triples.orchard_bridge_gap

/- Numerical branches for 180 through 191. The real reduction and
   label certificates are hypotheses. The earlier input takes over
   at 192. The projection and Fourier alternative is independent. -/
namespace OrchardQuarter

def Near (n : Int) : Prop :=
  ∃ m k : Int, n=m+k ∧ Region m k ∧
   ((∃ x : Int, m-8 < 2*x ∧ x < m-5 ∧ (m-x)*x ≤ cap m k ∧
       (m-x)*(x-2*k-2) ≤ 2*(n-4)) ∨
    (∃ s : Int, 0 ≤ s ∧ s*(m-2*k-9) ≤ 2*(n-4) ∧
      2*(s*(m-2*k-9))-s*(s-1) ≤ 2*(n-4) ∧
      (cap m k < (m-s)*(m-2*s) → ∃ u r D M : Int, u=m-s ∧ 0 ≤ r ∧ 0 ≤ D ∧
        2*M ≤ m-8 ∧ r*(u-r) ≤ D ∧ Energy u r D M ∧
        D+2*s*(u-s) ≤ cap m k ∧ insert u (k+s) r ≤ 0 ∧ restore u (k+s) r D ≤ 0)))

theorem discard (n : Int) : ¬ Near n := by
  rintro ⟨m,k,rfl,h,alt⟩
  rcases alt with ⟨x,hx,hy,h₁,h₂⟩|⟨s,hs,h₁,h₂,hc⟩
  · have := split h h₁ h₂
    omega
  have hv := outliers h hs h₁ h₂
  obtain ⟨u,r,D,M,hu,hr,hd,hm,hc,he,hf,hi,ha⟩ := hc hv.2
  exact exclude h hs hv.1 hu hr hd hm hc he hf hi ha

end OrchardQuarter

namespace OrchardScale
open OrchardRange (cyclic_count)

def Input180 (n : Int) : Prop :=
  if 192 ≤ n then Input192 n
  else OrchardSmooth.Entire n ∨ OrchardQuarter.Near n ∨
    OrchardFive.First n ∨ OrchardBridge.Large n

theorem exclude_from_180 (n : Int) (hn : 180 ≤ n) : ¬ Input180 n := by
  unfold Input180
  split
  · exact exclude_from_192 _ (by omega)
  rintro (h|h|h|h)
  · exact OrchardSmooth.entire n (by omega) h
  · exact OrchardQuarter.discard n h
  · exact OrchardFive.exclude n hn (by omega) h
  · exact OrchardBridge.exclude_large n hn (by omega) h

theorem conditional_upper_180 (n triples : Int) (hn : 180 ≤ n)
    (reduction : n*(n-3)/6+1 < triples → Input180 n) :
    triples ≤ n*(n-3)/6+1 :=
  Int.le_of_not_gt (fun h => exclude_from_180 n hn (reduction h))

theorem conditional_maximum_180 (n answer witness : Int) (hn : 180 ≤ n)
    (reduction : n*(n-3)/6+1 < answer → Input180 n)
    (realised : witness ≤ answer)
    (count : 6*witness = n*n-3*n+2*(if n%3 = 0 then 3 else 1)) :
    answer = n*(n-3)/6+1 := by
  have hu := conditional_upper_180 n answer hn reduction
  have hc := cyclic_count n
  omega

end OrchardScale
#print axioms OrchardQuarter.discard
#print axioms OrchardScale.exclude_from_180
#print axioms OrchardScale.conditional_upper_180
#print axioms OrchardScale.conditional_maximum_180
