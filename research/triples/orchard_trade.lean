import triples.orchard_class_price

/- Local extension over the three sizes below 210. Keep the real
   reduction separate from the arithmetic of the two cut systems. -/
namespace OrchardTrade
open OrchardNear (numbers belongs)
open OrchardMesh (delta Z)
open OrchardJoint (P base maxSum secondaryOK Secondary)
open OrchardClass (Classes fits estimate)
set_option maxHeartbeats 85000000
set_option maxRecDepth 12000

def H (n : Int) := n*n-174*n+1268+173*delta n
def budget (n a : Int) :=
  if a ≤ 124 then (21*H n-10*Z n a-base (n-a)-1)/11
  else (1071*H n-198*Z n a-182*P n a-1)/873
def cutoff (n a : Int) := (Z n a-budget n a-1)/42

/-- Use a closed orbit only through order 112 in the first account.
    The second account can use the same upper limit. -/
def Short (n : Int) : Prop :=
  ∀ u : Int, 113 ≤ u → u ≤ 185 → 0 < OrchardAugment.base u (n-u)

theorem short_checked : (numbers 207 209).all (fun n =>
    (numbers 113 185).all (fun u => decide (0 < OrchardAugment.base u (n-u)))) = true := by
  decide +kernel

theorem short {n : Int} (hl : 207 ≤ n) (hu : n ≤ 209) : Short n := by
  intro u h₁ h₂
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp short_checked n (belongs hl hu)) u (belongs h₁ h₂))

def units (a : Int) := if a ≤ 125 then 975 else 1003
def allowance (a : Int) : Int :=
  if a ≤ 125 then 3890 else if a ≤ 127 then 4090 else
    if a = 128 then 4250 else if a = 129 then 4340 else 4470

theorem capacity : (numbers 83 89).all (fun k =>
    (numbers 0 16).all (secondaryOK k)) = true := by decide +kernel

theorem secondary {k e T : Int} (hl : 83 ≤ k) (hu : k ≤ 89) (h : Secondary k e T) :
    21*e ≤ 10*T+base k := by
  obtain ⟨t,S,ht,hb,hs,he,he'⟩ := h
  have hh := Int.mul_le_mul_of_nonneg_right (show 288 ≤ 1089-9*k by omega) ht
  have hc := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp capacity k (belongs hl hu)) t (belongs ht (by omega)))
  omega

theorem checked : (numbers 207 209).all (fun n =>
    (numbers 120 130).all (fun a =>
      fits 38 (units a) 44 (allowance a) (cutoff n a) (budget n a))) = true := by
  decide +kernel

theorem side {n a j M w : Int} (hl : 207 ≤ n) (hu : n ≤ 209)
    (h₁ : 120 ≤ a) (h₂ : a ≤ 130)
    (h : Classes 38 (units a) 44 (allowance a) j M)
    (hw : w ≤ M) (hj : w+4*j ≤ Z n a) : w-38*j ≤ budget n a := by
  by_cases hb : j ≤ cutoff n a
  · have ht := List.all_eq_true.mp (List.all_eq_true.mp checked n (belongs hl hu)) a (belongs h₁ h₂)
    have := estimate ht hb h
    omega
  unfold cutoff at hb
  omega

def Direct (n a : Int) : Prop :=
  ∃ j k M N w z T e : Int,
    (Short n → Classes 38 (units a) 44 (allowance a) j M ∧
      Classes 38 (units a) 44 (allowance a) k N) ∧
    w ≤ M ∧ z ≤ N ∧ w+4*j ≤ Z n a ∧ z+4*k ≤ Z n a ∧
    w+4*j+z+4*k+T ≤ 2*Z n a ∧ 0 ≤ T ∧
    (if a ≤ 124 then ∃ e₁ e₂ t₁ t₂ : Int, e = e₁+e₂ ∧ T = t₁+t₂ ∧
      Secondary (n-a) e₁ t₁ ∧ Secondary (n-a) e₂ t₂
     else 7*e ≤ 12*T ∧ 72*(j+k)+9*T ≤ 2*P n a) ∧
    2*H n ≤ w+z-18*(j+k)+e

theorem exclude {n a : Int} (hl : 207 ≤ n) (hu : n ≤ 209)
    (h₁ : 120 ≤ a) (h₂ : a ≤ 130) : ¬ Direct n a := by
  rintro ⟨j,k,M,N,w,z,T,e,hc,hw,hz,hj,hk,hZ,_,hpay,hH⟩
  obtain ⟨hm,hn⟩ := hc (short hl hu)
  have hs := side hl hu h₁ h₂ hm hw hj
  have ht := side hl hu h₁ h₂ hn hz hk
  unfold budget at hs ht
  split at hpay
  · obtain ⟨e₁,e₂,t₁,t₂,rfl,rfl,h₃,h₄⟩ := hpay
    have hh := secondary (by omega) (by omega) h₃
    have hi := secondary (by omega) (by omega) h₄
    rw [ite_eq_left (by omega)] at hs ht
    omega
  · obtain ⟨he,hb⟩ := hpay
    rw [ite_eq_right (by omega)] at hs ht
    omega

end OrchardTrade
#print axioms OrchardTrade.short
#print axioms OrchardTrade.secondary
#print axioms OrchardTrade.checked
#print axioms OrchardTrade.side
#print axioms OrchardTrade.exclude
