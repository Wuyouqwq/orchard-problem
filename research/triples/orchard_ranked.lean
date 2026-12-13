import triples.orchard_scale_cost
import triples.orchard_density

/- Split off the only possible large pair of complete orbits.
   All rates here refer to the price on the original integer labels.
   The flow certificates and the real group reduction are separate. -/
namespace OrchardRanked
open OrchardAugment (ranked margin)
open OrchardScale (Payment spare den half_paid)
open OrchardChains (ints)
open OrchardNear (belongs)
open OrchardMesh (Z)
open OrchardCredit (H18)
set_option maxHeartbeats 38000000
set_option maxRecDepth 12000

def Short (n : Int) := ∀ s : Int, s ≤ 185 → margin s (n-s) 0 ≤ 0 → s ≤ 119
theorem full_checked : (ints 216 227).all (fun n =>
    (ints 120 185).all (fun s => decide (0 < margin s (n-s) 0))) = true := by decide +kernel
theorem short (n : Int) (hl : 216 ≤ n) (hu : n ≤ 227) : Short n := by
  intro s hs h
  by_cases little : s ≤ 119
  · exact little
  have := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp full_checked n
    (belongs hl hu)) s (belongs (by omega) hs))
  omega

def bonus (a : Int) : Int :=
  [4840,5000,5100,5270,5370,5550,5640,5830,5920][(a-133).toNat]?.getD 0

/-- Keep only classes with strictly positive excess at 38 for this
    comparison. The actual number of chains in the pure budget is unchanged. -/
structure Piece (a j u : Int) : Prop where
  size : 0 ≤ j
  positive : 38*j < u
  pairs : 3*u ≤ 2*j*j
  linear : 15*u ≤ ranked a*j
  intercept : u ≤ 38*j+bonus a

theorem size {a j u : Int} (h : Piece a j u) : 58 ≤ j := by
  have hj := h.size
  have hp := h.positive
  have hq := h.pairs
  by_cases small : j ≤ 57
  · have hb := Int.mul_nonneg (show 0 ≤ 2*j by omega) (show 0 ≤ 57-j by omega)
    rw [Int.mul_sub,Int.mul_right_comm 2 j 57] at hb
    omega
  omega

/-- After the distinguished class is removed, every two-cycle class
    has order at most 47. Every other class has the three-set bound. -/
inductive Rest (a : Int) : Int → Int → Prop where
  | empty : Rest a 0 0
  | add {i u j w} : Piece a i u → (u ≤ 47*i ∨ 2*u ≤ i*i+3) →
      Rest a j w → Rest a (i+j) (u+w)

theorem rest {a j w : Int} (h : Rest a j w) :
    (j = 0 ∧ w = 0 ∨ 58 ≤ j) ∧ 3*w ≤ 2*j*j ∧ 15*w ≤ ranked a*j ∧
    (w ≤ 47*j ∨ 2*w ≤ j*j+3) := by
  induction h with
  | empty => simp
  | @add i u j w p hb _ ih =>
    have hi := size p
    obtain ⟨hj,hq,hr,hw⟩ := ih
    have hj' : 0 ≤ j := by omega
    have hl := p.linear
    refine ⟨Or.inr (by omega),OrchardDensity.squares (by omega) hj' p.pairs hq,
      by rw [Int.mul_add (ranked a) i j]; omega,?_⟩
    rcases hj with ⟨rfl,rfl⟩|hj
    · simpa using hb
    have eq : (i+j)*(i+j) = i*i+j*j+2*(i*j) := by grind
    have b₁ := Int.mul_le_mul_of_nonneg_left hj (show 0 ≤ i by omega)
    have b₂ := Int.mul_le_mul_of_nonneg_right hi hj'
    have bi := Int.mul_nonneg (show 0 ≤ i by omega) (show 0 ≤ i by omega)
    have bj := Int.mul_nonneg hj' hj'
    rcases hb with hb|hb <;> rcases hw with hw|hw <;> omega

/-- The exceptional class, if present with positive excess, comes
    first. Otherwise choose any positive class. Dropping nonpositive
    terms can only increase the comparison at price 38. -/
def Book (a j M : Int) : Prop :=
  M ≤ 38*j ∨ ∃ i u t w : Int, Piece a i u ∧ Rest a t w ∧ i+t ≤ j ∧
    M-38*j ≤ u+w-38*(i+t)

def barrier (n a : Int) :=
  ((21*H18 n-10*Z n a)*den n a-26*spare n a-1)/(11*den n a)

def cutoff (n a : Int) := (Z n a-barrier n a-1)/42

def ordinary (a t : Int) : Int :=
  min (min (2*t*t/3) (ranked a*t/15)) (max (47*t) ((t*t+3)/2))
def upper (a i : Int) : Int := min (2*i*i/3) (ranked a*i/15)

def fits (n a : Int) : Bool :=
  let D := barrier n a
  let J := cutoff n a
  decide (0 < den n a ∧ 0 ≤ bonus a ∧ bonus a ≤ D ∧ 570 ≤ ranked a ∧
    (21*H18 n-10*Z n a-11*D)*den n a > 26*spare n a ∧ Z n a-42*(J+1) ≤ D) &&
  (ints 58 (J-58)).all (fun i =>
    decide (upper a i+ordinary a (J-i)-38*J ≤ D))

theorem checked : (ints 225 227).all (fun n =>
    (ints 133 141).all (fits n)) = true := by decide +kernel

theorem extend {a t w l : Int} (ha : 570 ≤ ranked a) (ht : 58 ≤ t)
    (hl : t ≤ l) (hq : 3*w ≤ 2*t*t) (hr : 15*w ≤ ranked a*t)
    (ho : w ≤ 47*t ∨ 2*w ≤ t*t+3) :
    w-38*t ≤ ordinary a l-38*l := by
  have mul := Int.mul_le_mul_of_nonneg_right ha (show 0 ≤ l-t by omega)
  rw [Int.mul_sub,Int.mul_sub] at mul
  have diff := Int.mul_nonneg (show 0 ≤ l-t by omega) (show 0 ≤ l+t-76 by omega)
  have eq : (l-t)*(l+t-76) = l*l-t*t-76*(l-t) := by grind
  rw [show 2*t*t = 2*(t*t) by grind] at hq
  unfold ordinary
  rw [show 2*l*l = 2*(l*l) by grind]
  omega

theorem side {n a j M w : Int} (ht : fits n a = true) (h : Book a j M)
    (hw : w ≤ M) (hj : w+4*j ≤ Z n a) : w-38*j ≤ barrier n a := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨_,hb,hb',hr,_,he⟩ := of_decide_eq_true h₁
  by_cases late : cutoff n a < j
  · omega
  rcases h with h|⟨i,u,t,v,hp,hv,hsize,hgain⟩
  · omega
  have hi := size hp
  obtain ⟨hsmall,hq,hl,ho⟩ := rest hv
  rcases hsmall with ⟨rfl,rfl⟩|hsmall
  · have := hp.intercept
    omega
  have ha := of_decide_eq_true (List.all_eq_true.mp h₂ i (belongs hi (by omega)))
  have hu : u ≤ upper a i := by
    have := hp.pairs
    have := hp.linear
    unfold upper
    omega
  have hext := extend (l := cutoff n a-i) hr hsmall (by omega) hq hl ho
  omega

def Direct (n a : Int) : Prop :=
  ∃ j k M N w z Y O v e : Int, (Short n → Payment n a O v ∧ Book a j M ∧ Book a k N) ∧
    w ≤ M ∧ z ≤ N ∧ w+4*j ≤ Z n a ∧ z+4*k ≤ Z n a ∧
    w+4*j+z+4*k+Y+O ≤ 2*Z n a ∧ Y ≤ v ∧
    7*e ≤ 7*Y+12*O ∧ 2*H18 n ≤ w+z-18*(j+k)+e

theorem exclusion (n a : Int) (hl : 225 ≤ n) (hu : n ≤ 227)
    (hb : 133 ≤ a) (ha : a ≤ 141) : ¬ Direct n a := by
  rintro ⟨j,k,M,N,w,z,Y,O,v,e,hc,hw,hz,hj,hk,hZ,hY,he,hH⟩
  obtain ⟨h,h₁,h₂⟩ := hc (short n (by omega) hu)
  have ht := List.all_eq_true.mp (List.all_eq_true.mp checked n (belongs hl hu)) a (belongs hb ha)
  have hs := side ht h₁ hw hj
  have hs' := side ht h₂ hz hk
  have hp := half_paid n a O v (by omega) h
  obtain ⟨_,_,_,_,_,_,hv,_⟩ := h
  obtain ⟨hd,_,_,_,hi,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
  have hm := Int.mul_le_mul_of_nonneg_right
    (show 4*(21*H18 n-10*Z n a-11*barrier n a) ≤ 26*(2*O+v) by omega)
    (show 0 ≤ den n a by omega)
  rw [Int.mul_assoc 4,Int.mul_assoc 26] at hm
  omega

end OrchardRanked
#print axioms OrchardRanked.full_checked
#print axioms OrchardRanked.short
#print axioms OrchardRanked.rest
#print axioms OrchardRanked.checked
#print axioms OrchardRanked.side
#print axioms OrchardRanked.exclusion
