import triples.orchard_deep_cut_scan

/- Numerical part of segment.md. The real path order, projection
   tracks, group law and the interpretation of the counts are inputs. -/
namespace OrchardSegment
open OrchardDeepCut (numbers belongs f)
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000000

def triangle (v : Int) := max 0 (v+1)*max 0 (v+2)/2

/-- Ordered triples of different indices summing to t in [0,s-1]. -/
def count (s t : Int) :=
  let rep := max 0 (min (s-1) (t/2) - max 0 ((t-s+2)/2) + 1)
  triangle t - 3*triangle (t-s) + 3*triangle (t-2*s) - 3*rep +
    (if t%3=0 then 2 else 0)

/-- Minimum number of unordered chords from all n-s other points. -/
def need (n s H : Int) :=
  let l := n-s
  let N := s*(s-1)-H
  max ((N-2*f n+(n+1)%2*l+1)/2) ((N+2*l*(s-l+1)-2*f n+5)/6)

def order (n m u : Int) :=
  let k := n-m
  8*(((n-u)*(2*u-n+1)-f n+2*k-1)/(2*k))-45

def two (n m s q t : Int) :=
  let H := count s t + count s (3*(s-1)-q-t)
  need n s H ≤ (m-s)*(s/2)+(n-m)*((q+45)/8)

instance (n m s q t : Int) : Decidable (two n m s q t) := by
  unfold two; dsimp; infer_instance

def marks (s D : Int) := max ((2*D+1)/5) (max ((s+18)/5) ((s-1+10)/4))

def one (n m s t : Int) :=
  let C := t-(s-1)
  let D := s-1-C
  let H := need n s (count s t)
  H ≤ (n-s)*(s/2) ∧
    (0 < C → C ≤ D → H ≤ (n-m)*marks s D+(s+1)/2+(m-s)*((D+1)/2))

instance (n m s t : Int) : Decidable (one n m s t) := by
  unfold one; dsimp; infer_instance

def check (n m s : Int) : Bool :=
  decide (s ≤ m ∧ m < n ∧ 3*(s-1) < 2*order n m m ∧
    (n-s)*(s/2) < need n s 0) &&
  (numbers s m).all (fun u => decide (order n m m ≤ order n m u)) &&
  (numbers 0 (3*(s-1)/2)).all (fun t => decide (¬ one n m s t)) &&
  (numbers (order n m m) (3*(s-1))).all (fun q =>
    (numbers 0 (3*(s-1)-q)).all (fun t => decide (¬ two n m s q t)))

/-- If there is no nominal triple, use the first branch. Otherwise
    the collinear sum is literal, or has two lifts. Three lifts would
    require order at most half the length of the sum interval. -/
def Pattern (n m s : Int) : Prop :=
  need n s 0 ≤ (n-s)*(s/2) ∨
  (∃ t : Int, 0 ≤ t ∧ 2*t ≤ 3*(s-1) ∧ one n m s t) ∨
  (∃ u q : Int, s ≤ u ∧ u ≤ m ∧ order n m u ≤ q ∧
    (2*q ≤ 3*(s-1) ∨
      ∃ t : Int, 0 ≤ t ∧ t+q ≤ 3*(s-1) ∧ two n m s q t))

theorem exclude {n m s : Int} (hc : check n m s = true) : ¬ Pattern n m s := by
  obtain ⟨ha,h₂⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb,h₁⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨hd,hu⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨_,_,hord,hneed⟩ := of_decide_eq_true hd
  rintro (h | ⟨t,h₀,ht,h⟩ | ⟨u,q,h₀,h',hq,h⟩)
  · omega
  · exact of_decide_eq_true (List.all_eq_true.mp h₁ t (belongs h₀ (by omega))) h
  have hr := of_decide_eq_true (List.all_eq_true.mp hu u (belongs h₀ h'))
  rcases h with h|⟨t,ht,ht',h⟩
  · omega
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h₂ q (belongs (by omega) (by omega))) t
    (belongs ht (by omega))) h

end OrchardSegment
#print axioms OrchardSegment.exclude
