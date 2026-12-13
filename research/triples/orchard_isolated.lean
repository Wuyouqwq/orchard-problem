import triples.orchard_scale_cost
import triples.orchard_density

/- A separate estimate on the two actual systems. Keep the chain
   counts integral until applying the common mixed budget. -/
namespace OrchardScale
open OrchardChains (ints)
open OrchardNear (belongs)
open OrchardMesh (Z)
open OrchardCredit (H18)
open OrchardAugment (margin)
set_option maxHeartbeats 36000000
set_option maxRecDepth 10000

def rate5 (a : Int) := 3*a-(if a < 148 then 23 else 33)
def capacity (a : Int) :=
  max ((3*(a-8)*(a-8)+12)/4) (3*(a/2)*(a/2-7))

/-- A complete orbit used on its own is closed under completion.
    For a violation, its augmented margin at zero holes cannot be positive. -/
theorem full_checked : (ints 228 245).all (fun n =>
    (ints 129 150).all (fun s => decide (0 < margin s (n-s) 0))) = true := by decide +kernel

structure ClassLimit (n a j u : Int) : Prop where
  nonnegative : 0 ≤ j
  pairs : 3*u ≤ 2*j*j
  model : (∃ s : Int, s ≤ a ∧ margin s (n-s) 0 ≤ 0 ∧ 5*u ≤ max 90 (3*s-23)*j) ∨
    (u ≤ capacity a ∧ 5*u ≤ rate5 a*j)

theorem class_limit {n a j u : Int} (hl : 228 ≤ n) (hu : n ≤ 245) (ha : a ≤ 150)
    (h : ClassLimit n a j u) :
    2*u ≤ 147*j ∨ (111 ≤ j ∧ u ≤ capacity a ∧ 5*u ≤ rate5 a*j) := by
  obtain ⟨hj,hs,hm⟩ := h
  by_cases little : j ≤ 110
  · have hq := Int.mul_nonneg (show 0 ≤ 2*j by omega) (show 0 ≤ 110-j by omega)
    rw [Int.mul_sub,Int.mul_right_comm 2 j 110] at hq
    exact Or.inl (by omega)
  rcases hm with ⟨s,he,hm,hr⟩|other
  · have small : s ≤ 128 := by
      by_cases ok : s ≤ 128
      · exact ok
      have := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp full_checked n
        (belongs hl hu)) s (belongs (by omega) (by omega)))
      omega
    have ht := Int.mul_le_mul_of_nonneg_right (show max 90 (3*s-23) ≤ 361 by omega) hj
    exact Or.inl (by omega)
  exact Or.inr ⟨by omega,other⟩

inductive Classes (n a : Int) : Int → Int → Prop where
  | empty : Classes n a 0 0
  | add {t u j M} : ClassLimit n a t u → Classes n a j M → Classes n a (t+j) (u+M)

theorem split_classes {n a j M : Int} (hl : 228 ≤ n) (hu : n ≤ 245) (ha : a ≤ 150)
    (h : Classes n a j M) :
    0 ≤ j ∧ 3*M ≤ 2*j*j ∧ (2*M ≤ 147*j ∨ ∃ t u : Int,
      111 ≤ t ∧ t ≤ j ∧ u ≤ capacity a ∧ 5*u ≤ rate5 a*t ∧
      3*(M-u) ≤ 2*(j-t)*(j-t)) := by
  induction h with
  | empty => exact ⟨by decide,by decide,Or.inl (by decide)⟩
  | @add t u j M h _ ih =>
    have ht := h.nonnegative
    have hp := h.pairs
    obtain ⟨hj,hm,rest⟩ := ih
    refine ⟨by omega,OrchardDensity.squares ht hj hp hm,?_⟩
    rcases class_limit hl hu ha h with low|⟨lo,hc,hr⟩
    · rcases rest with cheap|⟨v,w,hv,hj',hc,hr,hw⟩
      · exact Or.inl (by omega)
      have := OrchardDensity.squares ht (show 0 ≤ j-v by omega) hp hw
      rw [show t+(j-v) = t+j-v by omega,show u+(M-w) = u+M-w by omega] at this
      exact Or.inr ⟨v,w,hv,by omega,hc,hr,this⟩
    · refine Or.inr ⟨t,u,lo,by omega,hc,hr,?_⟩
      rw [show t+j-t = j by omega,show u+M-u = M by omega]
      exact hm

/-- Largest integer strictly below the target for M - 40j. -/
def barrier (n a : Int) :=
  (7*(2*H18 n-Z n a)*den n a-17*spare n a-1)/(7*den n a)
def cutoff (n a : Int) := (Z n a-barrier n a-1)/44

def fits (n a : Int) : Bool :=
  let D := barrier n a
  let J := cutoff n a
  decide (0 < den n a ∧ 7*(2*H18 n-Z n a-D)*den n a > 17*spare n a ∧
    Z n a-44*(J+1) ≤ D ∧ 67*J ≤ 2*D) &&
    (ints 111 J).all (fun t =>
      let C := min (capacity a) (rate5 a*t/5)
      decide (C-40*t ≤ D ∧ 3*C+2*(J-t)*(J-t)-120*J ≤ 3*D+2))

theorem fits_checked : (ints 228 245).all (fun n =>
    (ints (if n ≤ 230 then 136 else 143) (largest n)).all (fits n)) = true := by decide +kernel

theorem side {n a j M w : Int} (hl : 228 ≤ n) (hu : n ≤ 245) (ha : a ≤ 150)
    (ht : fits n a = true) (h : Classes n a j M) (hw : w ≤ M)
    (hz : w+4*j ≤ Z n a) : w-40*j ≤ barrier n a := by
  obtain ⟨_,_,hi,hcheap⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
  by_cases hj : j ≤ cutoff n a
  · obtain ⟨_,_,cheap|⟨t,u,hlo,hj',hc,hr,hrem⟩⟩ := split_classes hl hu ha h
    · omega
    let J := cutoff n a
    have h₁ := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).2
      t (belongs hlo (by omega)))
    have h₂ : u ≤ min (capacity a) (rate5 a*t/5) := by omega
    by_cases short : j-t ≤ 60
    · have h₃ := Int.mul_nonneg (show 0 ≤ 2*(j-t) by omega) (show 0 ≤ 60-(j-t) by omega)
      rw [Int.mul_sub,Int.mul_right_comm 2 (j-t) 60] at h₃
      omega
    have h₃ := Int.mul_nonneg (show 0 ≤ J-j by omega) (show 0 ≤ 2*(J-t)+2*(j-t)-120 by omega)
    have eq : (J-j)*(2*(J-t)+2*(j-t)-120) =
        2*(J-t)*(J-t)-120*J-2*(j-t)*(j-t)+120*j := by grind
    unfold J at *
    omega
  omega

/-- M counts recognitions before the common exception deductions.
    The two systems have separate chain counts and a common pure budget. -/
def Isolated (n a : Int) : Prop :=
  ∃ j k M N w z Y O v e : Int, Payment n a O v ∧
    Classes n a j M ∧ Classes n a k N ∧ w ≤ M ∧ z ≤ N ∧
    w+4*j ≤ Z n a ∧ z+4*k ≤ Z n a ∧
    w+4*j+z+4*k+Y+O ≤ 2*Z n a ∧ Y ≤ v ∧
    7*e ≤ 7*Y+12*O ∧ 2*H18 n ≤ w+z-18*(j+k)+e

theorem isolated_exclusion (n a : Int) (hl : 228 ≤ n) (hu : n ≤ 245)
    (hb : (if n ≤ 230 then 136 else 143) ≤ a) (ha : a ≤ 150) : ¬ Isolated n a := by
  rintro ⟨j,k,M,N,w,z,Y,O,v,e,h,h₁,h₂,hw,hz,hj,hk,hZ,hY,he,hH⟩
  by_cases high : largest n < a
  · have := reduce_size n a O v (by omega) (by omega) (by unfold ceiling; split <;> omega) (fun _ => h)
    omega
  have ht := List.all_eq_true.mp (List.all_eq_true.mp fits_checked n (belongs hl hu)) a
    (belongs hb (by omega))
  have hs := side hl hu ha ht h₁ hw hj
  have hs' := side hl hu ha ht h₂ hz hk
  have hp := half_paid n a O v (by split at hb <;> omega) h
  obtain ⟨_,_,_,_,_,_,hv,_⟩ := h
  obtain ⟨hd,hi,_,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
  have hlow := Int.mul_le_mul_of_nonneg_right
    (show 28*(2*H18 n-Z n a-barrier n a) ≤ 17*(2*O+v) by omega)
    (show 0 ≤ den n a by omega)
  rw [Int.mul_assoc 28, Int.mul_assoc 17] at hlow
  rw [Int.mul_assoc 7] at hi
  omega

end OrchardScale
#print axioms OrchardScale.full_checked
#print axioms OrchardScale.class_limit
#print axioms OrchardScale.split_classes
#print axioms OrchardScale.fits_checked
#print axioms OrchardScale.side
#print axioms OrchardScale.isolated_exclusion
