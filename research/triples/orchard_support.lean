import triples.orchard_trade
import triples.orchard_diagonal

/- The price 24 on original paths controls L and S simultaneously.
   The high-size bound applies to S-z. It is essential here that
   L+S includes every nontriple cross pair. -/
namespace OrchardSupport
open OrchardNear (numbers belongs bonus E)
open OrchardAugment (ranked)
open OrchardDiagonal (bill)
open OrchardClass (Classes fits estimate)
open OrchardTrade (Short short)
set_option maxHeartbeats 210000000
set_option maxRecDepth 18000

def allowance (m : Int) :=
  let j := m/2
  3*j*(j-31)+288

def high (m : Int) := if m ≤ 165 then 96 else if m ≤ 169 then 94 else 92
def upper (n m : Int) :=
  if m ≤ 170 then (high m-1)*(m-high m+1)-1
  else m+m*(n-m)+E n
def U (n m : Int) := (n-m)*(m-(n-m)+1)
def target (n m : Int) :=
  if m < 155 then U n m else upper n m+1-m
def omitted (n m : Int) :=
  if m ≤ 170 then min (E n) ((2*(upper n m-m-U n m)+E n)/3) else E n

def cash (n m : Int) :=
  let t := target n m
  4*bill n-8*m*(n-m)-9*t+(if m < 155 then 0 else min (E n) (t-U n m))
def paths (n m : Int) :=
  (cash n m+(if m < 155 then E n/2 else 0))/72

def covers (n m : Int) : Bool :=
  fits 24 (ranked m) 57 (allowance m) (paths n m) (allowance m) &&
    decide (32*cash n m + 72*allowance m < 72*(m*(m-1)-target n m))

theorem checked207 : (numbers 131 170).all (covers 207) = true := by decide +kernel
theorem checked208 : (numbers 131 170).all (covers 208) = true := by decide +kernel
theorem checked209 : (numbers 131 170).all (covers 209) = true := by decide +kernel

theorem checked {n m : Int} (hl : 207 ≤ n) (hu : n ≤ 209)
    (lo : 131 ≤ m) (hi : m ≤ 170) : covers n m = true := by
  rcases (show n=207 ∨ n=208 ∨ n=209 by omega) with rfl|rfl|rfl
  · exact List.all_eq_true.mp checked207 m (belongs lo hi)
  · exact List.all_eq_true.mp checked208 m (belongs lo hi)
  exact List.all_eq_true.mp checked209 m (belongs lo hi)

/-- The cheaper system. For every m use d ≤ m + S - z from the
    off-diagonal completion failures and S ≤ m*k + g. -/
def Cover (n m d g : Int) : Prop :=
  ∃ S z J b v M : Int,
    0 ≤ z ∧ 0 ≤ g ∧ g+2*z ≤ E n ∧ U n m+g ≤ S ∧ S ≤ m*(n-m)+g ∧
    d ≤ m+S-z ∧ 2*J ≤ bill n ∧ 0 ≤ v ∧
    40*m*(n-m)+45*S+360*b+36*v ≤ 40*J+5*(g+z) ∧
    m*(m-1)+z ≤ S+M+8*b+3*v ∧
    (m ≤ 170 → Short n → Classes 24 (ranked m) 57 (allowance m) b M)

theorem reduced {n m S g z b v M J : Int} (ht : covers n m = true)
    (hz : 0 ≤ z) (hg : 0 ≤ g) (he : g+2*z ≤ E n) (hs : U n m+g ≤ S)
    (hj : 2*J ≤ bill n) (hv : 0 ≤ v)
    (hpay : 40*m*(n-m)+45*S+360*b+36*v ≤ 40*J+5*(g+z))
    (hl : m*(m-1)+z ≤ S+M+8*b+3*v)
    (hm : Classes 24 (ranked m) 57 (allowance m) b M) :
    155 ≤ m ∧ m+S-z ≤ upper n m := by
  obtain ⟨ht,hc⟩ := Bool.and_eq_true_iff.mp ht
  have hx := of_decide_eq_true hc
  rw [Int.mul_assoc 40] at hpay
  by_cases early : m < 155
  · have eq : cash n m = 4*bill n-8*(m*(n-m))-9*U n m := by
      simp only [cash, target]
      rw [ite_eq_left early,ite_eq_left early,Int.mul_assoc 8,Int.add_zero]
    have hb : b ≤ paths n m := by
      unfold paths
      rw [ite_eq_left early]
      omega
    have hw := estimate ht hb hm
    unfold target at hx
    rw [ite_eq_left early] at hx
    omega
  have hh : target n m = upper n m+1-m := by unfold target; rw [ite_eq_right early]
  refine ⟨by omega,?_⟩
  apply Classical.byContradiction
  intro h
  have eq : cash n m = 4*bill n-8*(m*(n-m))-9*target n m+
      min (E n) (target n m-U n m) := by
    simp only [cash]
    rw [ite_eq_right early,Int.mul_assoc 8]
  have hb : b ≤ paths n m := by
    unfold paths
    rw [ite_eq_right early]
    omega
  have hw := estimate ht hb hm
  omega

theorem bounds {n m d g : Int} (hl : 207 ≤ n) (hu : n ≤ 209)
    (lo : 131 ≤ m) (h : Cover n m d g) :
    155 ≤ m ∧ d ≤ upper n m ∧ g ≤ omitted n m := by
  obtain ⟨S,z,J,b,v,M,hz,hg,he,hs,hS,hd,hj,hv,hpay,hL,hc⟩ := h
  by_cases hi : m ≤ 170
  · obtain ⟨h₁,h₂⟩ := reduced (checked hl hu lo hi) hz hg he hs hj hv hpay hL (hc hi (short hl hu))
    unfold omitted
    rw [ite_eq_left hi]
    omega
  unfold upper omitted
  rw [ite_eq_right hi,ite_eq_right hi]
  omega

end OrchardSupport
#print axioms OrchardSupport.checked
#print axioms OrchardSupport.reduced
#print axioms OrchardSupport.bounds
