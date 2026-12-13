import triples.orchard_contact_budget
import triples.orchard_contact_width
import triples.orchard_branches

namespace OrchardTurn
open OrchardNear (numbers belongs E)
open OrchardAugment (margin)
open OrchardLosses (Small)
open OrchardDensity (Energy energy)
open OrchardSupport (upper omitted U)
open OrchardWindow (Cover bounds Ledger payment cash)
open OrchardOpenWidth (positions Accounts rates price)
open OrchardMesh (Z)
set_option maxHeartbeats 100000000
set_option maxRecDepth 14000

def M (n k : Int) := min (114-k) ((n-k-9)/2)

def Account (n k x : Int) : Prop :=
  let m := n-k
  ∃ g W b v L u : Int, Ledger n m W g b v L u ∧
    (x-2)*(m-x) ≤ U n m-E n/2+W ∧ (x-2*k-2)*(m-x) ≤ g ∧
    Accounts m (m-x) b u

def rangeOK (n k x : Int) : Bool :=
  let m := n-k
  let y := m-x
  decide (153 ≤ m ∧ m ≤ 162 ∧ 96 ≤ x ∧ 42 ≤ y ∧ y ≤ 66 ∧
    m-(y+1)/2 ≤ 133 ∧ upper n m < 95*(m-95) ∧ positions m y ≤ 135)

def floorW (n k x : Int) :=
  let m := n-k
  max 0 (max ((x-2)*(m-x)+E n/2-U n m) ((3*((x-2*k-2)*(m-x))+1)/2))

def costOK (n k x : Int) : Bool :=
  let m := n-k
  let t := floorW n k x
  let q := cash n m t
  let K := Z n m-t
  let r := price m (m-x)
  decide (3000 ≤ r ∧ r*q < 21600*K ∧ 6000*q < 21600*(K-1900))

theorem reject {n m W g b v L u t r I : Int} (h : Ledger n m W g b v L u)
    (ht : t ≤ W) (hr : 3000 ≤ r) (hc : r*cash n m t < 21600*(Z n m-t-I))
    (hu : 100*u ≤ r*b+100*I) : False := by
  obtain ⟨_,hv,hl,hb⟩ := payment h ht
  have h₁ := Int.mul_le_mul_of_nonneg_right hr hv
  have h₂ := Int.mul_le_mul_of_nonneg_right hr (show 0 ≤ W-t by omega)
  have h₃ := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ r by omega)
  have key : r*(2160*b+216*v+170*(W-t)) =
      2160*(r*b)+216*(r*v)+170*(r*(W-t)) := by grind
  rw [key,Int.mul_left_comm r 10] at h₃
  omega

theorem exclude (n k x : Int) (hr : rangeOK n k x = true) (ht : costOK n k x = true) :
    ¬ Account n k x := by
  rintro ⟨g,W,b,v,L,u,hl,hx,hy,h⟩
  have low : floorW n k x ≤ W := by
    obtain ⟨R,O,D,j,Y,hg,he,_,hO,hD,hW,_⟩ := hl
    unfold floorW
    dsimp only
    omega
  obtain ⟨h₁,h₂,_,_,hz,hw,_⟩ := of_decide_eq_true hr
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true ht
  rcases rates h₁ h₂ hz hw h with big|small
  · exact reject (I:=0) hl low ha (by omega) (by omega)
  exact reject (r:=6000) (I:=1900) hl low (by omega) hc (by omega)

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
  decide (153 ≤ m ∧ 10 ≤ k ∧ k ≤ 63 ∧ d < (m-6)*(m-12) ∧
      0 ≤ g ∧ g < 7*(m-8-d/m-k-1) ∧ 0 < M n k ∧ 2*M n k < m-8) &&
    (numbers 0 6).all (endpoints n k) &&
    (numbers (M n k+1) (m-9)).all (fun x =>
      decide (d < x*(m-x) ∨ g < (x-2*k-2)*(m-x)) ||
        (rangeOK n k x && costOK n k x))

theorem checked : (numbers 204 206).all (fun n =>
    (numbers (n-173) (n-153)).all (scan n)) = true := by decide +kernel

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

theorem endpoint_proof (n k s r : Int) (_hm : 153 ≤ n-k)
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
  ∃ k d g : Int, 1 ≤ k ∧ 128 ≤ n-k ∧ ¬ Small (n-k) k ∧
    Cover n (n-k) d g ∧
    (153 ≤ n-k → ((∃ x : Int, M n k < x ∧ x < n-k-8 ∧ x*(n-k-x) ≤ d ∧
      (x-2*k-2)*(n-k-x) ≤ g ∧ (rangeOK n k x = true → Account n k x)) ∨
     (∃ s r : Int, 0 ≤ s ∧ 0 ≤ r ∧ s*(n-k-8-d/(n-k)-k-1) ≤ g ∧
      Energy (n-k-s) r (M n k) (d-2*s*(n-k-2*s)) ∧ margin (n-k-s) (k+s) r ≤ 0)))

theorem exclude_large (n : Int) (lo : 204 ≤ n) (hi : n ≤ 206) : ¬ Large n := by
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

end OrchardTurn
#print axioms OrchardTurn.exclude
#print axioms OrchardTurn.checked
#print axioms OrchardTurn.gap
#print axioms OrchardTurn.endpoint_proof
#print axioms OrchardTurn.exclude_large
