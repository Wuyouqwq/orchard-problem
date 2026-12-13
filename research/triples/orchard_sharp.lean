import triples.orchard_support
import triples.orchard_width96
import triples.orchard_branches

/- The loss gap from the support estimate and three alternative rates.
   Only scan intermediate losses after using both omitted-pair tests. -/
namespace OrchardSharp
open OrchardNear (numbers belongs bonus E)
open OrchardAugment (margin)
open OrchardLosses (Small)
open OrchardDensity (Energy energy)
open OrchardDiagonal (M lower bill budget)
open OrchardSupport (Cover bounds upper omitted)
open OrchardWidth (positions padding extra Accounts rates)
set_option maxHeartbeats 110000000
set_option maxRecDepth 16000

def Account (n k x : Int) : Prop :=
  let m := n-k
  let U := k*(m-k+1)
  ∃ S g z J b v L M : Int, U+g ≤ S ∧ 0 ≤ g ∧ g+2*z ≤ E n ∧
    2*J ≤ bill n ∧
    40*m*k+45*S+360*b+36*v ≤ 40*J+5*(g+z) ∧
    (x-2)*(m-x) ≤ S-z ∧ 0 ≤ z ∧ (x-2*k-2)*(m-x) ≤ g ∧
    0 ≤ v ∧ m*(m-1) ≤ L+S ∧ L ≤ M+8*b+3*v ∧ Accounts m (m-x) b M

def rangeOK (n k x : Int) : Bool :=
  let m := n-k
  let y := m-x
  decide (155 ≤ m ∧ m ≤ 164 ∧ 96 ≤ x ∧ 42 ≤ y ∧ y ≤ 68 ∧
    m-(y+1)/2 ≤ 137 ∧ upper n m < 95*(m-95) ∧ positions m y ≤ padding m)

def costOK (n k x : Int) : Bool :=
  let m := n-k
  let P := budget n k x
  let K := m*(m-1)-lower m k x
  decide (64*P < 720*(K-extra m) ∧ 137*P < 720*(K+16350) ∧ 67*P < 720*(K-1700))

theorem exclude (n k x : Int) (hr : rangeOK n k x = true) (ht : costOK n k x = true) :
    ¬ Account n k x := by
  rintro ⟨S,g,z,J,b,v,L,M,hS,hg,hz,hJ,hpay,hx,hz₀,hx',hv,hL,hM,h⟩
  rw [Int.mul_assoc 40 (n-k)] at hpay
  unfold E at hz
  have low : lower (n-k) k x ≤ S := by unfold lower; omega
  have pay : 720*b+72*v+70*(S-lower (n-k) k x) ≤ budget n k x := by
    unfold budget
    dsimp only
    omega
  obtain ⟨hl,hu,_,_,hy,hz',_⟩ := of_decide_eq_true hr
  have hp := of_decide_eq_true ht
  have hm := rates hl hu hy hz' h
  omega

def retained (n k s : Int) := upper n (n-k)-2*s*(n-k-2*s)
def rad (n k s : Int) :=
  let u := n-k-s
  (6*retained n k s+4*u*M n k)/(9*(u-M n k))

def endpoints (n k s : Int) : Bool :=
  let u := n-k-s
  let v := rad n k s
  decide (0 < v ∧ 0 < margin u (k+s) 0 ∧ 0 < margin u (k+s) v)

def scan (n k : Int) : Bool :=
  let m := n-k
  let d := upper n m
  let g := omitted n m
  decide (155 ≤ m ∧ 10 ≤ k ∧ k ≤ 63 ∧ d < (m-6)*(m-12) ∧
      0 ≤ g ∧ g < 7*(m-8-d/m-k-1) ∧ 0 < M n k ∧ 2*M n k < m-8) &&
    (numbers 0 6).all (endpoints n k) &&
    (numbers (M n k+1) (m-9)).all (fun x =>
      decide (d < x*(m-x) ∨ g < (x-2*k-2)*(m-x)) ||
        (rangeOK n k x && costOK n k x))

theorem checked : (numbers 207 209).all (fun n =>
    (numbers (n-173) (n-155)).all (scan n)) = true := by decide +kernel

theorem gap (n k x : Int) (ht : scan n k = true)
    (hd : x*(n-k-x) ≤ upper n (n-k))
    (he : (x-2*k-2)*(n-k-x) ≤ omitted n (n-k))
    (hs : rangeOK n k x = true → Account n k x) :
    x ≤ M n k ∨ n-k-8 ≤ x := by
  apply Classical.byContradiction
  intro hh
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).2 x
    (belongs (by omega) (by omega))
  rcases Bool.or_eq_true_iff.mp h with g|g
  · have := of_decide_eq_true g
    omega
  obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp g
  exact exclude n k x hr hc (hs hr)

theorem endpoint_proof (n k s r : Int) (hm : 155 ≤ n-k)
    (h₀ : 0 < M n k) (hm' : 2*M n k < n-k-8) (ht : (numbers 0 6).all (endpoints n k) = true)
    (hs : 0 ≤ s) (hs' : s ≤ 6) (hr : 0 ≤ r)
    (h : Energy (n-k-s) r (M n k) (retained n k s)) :
    0 < margin (n-k-s) (k+s) r := by
  obtain ⟨_,hlo,hhi⟩ := of_decide_eq_true (List.all_eq_true.mp ht s (belongs hs hs'))
  have hv : r ≤ rad n k s := by
    apply (Int.le_ediv_iff_mul_le (show 0 < 9*(n-k-s-M n k) by omega)).2
    have he := energy _ _ _ _ (by omega) hr h₀ h
    rw [Int.mul_comm r,Int.mul_right_comm 9]
    exact he
  let u := n-k-s
  let v := rad n k s
  by_cases good : 0 ≤ 2*u-2*r-3*(k+s)-3
  · have ha := Int.mul_nonneg hr good
    have eq : margin u (k+s) r = margin u (k+s) 0+r*(2*u-2*r-3*(k+s)-3) := by
      unfold margin; grind
    unfold u at *
    omega
  have ha := Int.mul_nonneg (show 0 ≤ v-r from Int.sub_nonneg.mpr hv)
    (show 0 ≤ 2*(v+r)-2*u+3*(k+s)+3 by unfold v; omega)
  have eq : margin u (k+s) r = margin u (k+s) v+(v-r)*(2*(v+r)-2*u+3*(k+s)+3) := by
    unfold margin; grind
  unfold v u at *
  omega

/-- In the nonuniform large-cubic case geometry supplies either an
    intermediate overlap or a closed retained coset. In the latter
    case the outlier charge and the augmented inequality are needed
    before knowing the numerical bounds on outliers or holes. -/
def Large (n : Int) : Prop :=
  ∃ k d g : Int, 1 ≤ k ∧ 131 ≤ n-k ∧ ¬ Small (n-k) k ∧
    Cover n (n-k) d g ∧
    (155 ≤ n-k → ((∃ x : Int, M n k < x ∧ x < n-k-8 ∧ x*(n-k-x) ≤ d ∧
      (x-2*k-2)*(n-k-x) ≤ g ∧ (rangeOK n k x = true → Account n k x)) ∨
     (∃ s r : Int, 0 ≤ s ∧ 0 ≤ r ∧ s*(n-k-8-d/(n-k)-k-1) ≤ g ∧
      Energy (n-k-s) r (M n k) (d-2*s*(n-k-2*s)) ∧ margin (n-k-s) (k+s) r ≤ 0)))

theorem exclude_large (n : Int) (lo : 207 ≤ n) (hi : n ≤ 209) : ¬ Large n := by
  rintro ⟨k,d,g,hk,hm,hn,hc,alt⟩
  obtain ⟨hl,hd,hg⟩ := bounds lo hi hm hc
  have hu : n-k ≤ 173 := by unfold Small at hn; omega
  have ht := List.all_eq_true.mp (List.all_eq_true.mp checked n (belongs lo hi))
    k (belongs (by omega) (by omega))
  rcases alt hl with ⟨x,hx,hx',h₁,h₂,h₃⟩|⟨s,r,hs,hr,hout,hE,hmargin⟩
  · have := gap n k x ht (Int.le_trans h₁ hd) (Int.le_trans h₂ hg) h₃
    omega
  obtain ⟨h₀,_,_,_,_,h₇,hM,hM'⟩ := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).1
  have hdiv := Int.ediv_le_ediv (show 0 < n-k by omega) hd
  have hsmall : s ≤ 6 := by
    by_cases high : 7 ≤ s
    · have hprod := Int.mul_nonneg (show 0 ≤ s-7 by omega)
        (show 0 ≤ n-k-8-d/(n-k)-k-1 by omega)
      rw [Int.sub_mul] at hprod
      omega
    omega
  have hE' : Energy (n-k-s) r (M n k) (retained n k s) := by
    obtain ⟨b,e,hb,hD,ha,hl,hu⟩ := hE.counts
    exact ⟨b,e,hb,by unfold retained; omega,ha,hl,hu⟩
  have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).2
  have := endpoint_proof n k s r (by omega) hM hM' hh hs hsmall hr hE'
  omega

end OrchardSharp
#print axioms OrchardSharp.exclude
#print axioms OrchardSharp.checked
#print axioms OrchardSharp.gap
#print axioms OrchardSharp.endpoint_proof
#print axioms OrchardSharp.exclude_large
