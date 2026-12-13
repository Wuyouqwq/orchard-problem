import triples.orchard_fold
import triples.orchard_branches

/- A uniform linear rate after ruling out a second large full pair
   or bounding the width of a folded pencil.  The two bills retain
   the actual ordered nontriples and the two cross diagonals. -/
namespace OrchardPeak
open OrchardNear (numbers belongs bonus E)
open OrchardAugment (W bound minimum cap omitted margin eliminate Cover)
open OrchardLosses (Small covers_small)
open OrchardDensity (Energy)
open OrchardDiagonal (M endpoints retained endpoint_proof lower bill budget)
open OrchardFold (rate positions high)
set_option maxHeartbeats 110000000
set_option maxRecDepth 16000

def early (n : Int) : Bool := decide (n ≤ 224)

def Account (n k x : Int) : Prop :=
  let m := n-k
  let U := k*(m-k+1)
  ∃ S g z J b v L M : Int, U+g ≤ S ∧ 0 ≤ g ∧ g+2*z ≤ E n ∧
    2*J ≤ bill n ∧
    40*m*k+45*S+360*b+36*v ≤ 40*J+5*(g+z) ∧
    (x-2)*(m-x) ≤ S-z ∧ 0 ≤ z ∧ (x-2*k-2)*(m-x) ≤ g ∧
    0 ≤ v ∧ m*(m-1) ≤ L+S ∧ L ≤ M+8*b+3*v ∧ OrchardFold.Classes (early n) m (m-x) b M

def rangeOK (n k x : Int) : Bool :=
  let m := n-k
  let y := m-x
  decide (157 ≤ m ∧ m ≤ 178 ∧ high (early n) m ≤ x ∧ 0 < y ∧
    cap n k < (high (early n) m-1)*(m-high (early n) m+1) ∧ 130 ≤ positions (early n) m y ∧ positions (early n) m y ≤ 185)

def costOK (n k x : Int) : Bool :=
  let m := n-k
  let R := rate (early n) m (m-x)+120
  decide (450 ≤ R ∧ R*budget n k x < 10800*(m*(m-1)-lower m k x))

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
  obtain ⟨hl,hu,_⟩ := of_decide_eq_true hr
  obtain ⟨hrate,hcost⟩ := of_decide_eq_true ht
  let R := rate (early n) (n-k) (n-k-x)+120
  let T := lower (n-k) k x
  have hm := OrchardFold.combined hl hu h
  have c₁ := Int.mul_le_mul_of_nonneg_left pay (show 0 ≤ R by unfold R; omega)
  have c₂ := Int.mul_le_mul_of_nonneg_right (show 450 ≤ R from hrate) hv
  have c₃ := Int.mul_le_mul_of_nonneg_right (show 450 ≤ R from hrate)
    (show 0 ≤ S-T by unfold T; omega)
  have eq : R*(720*b+72*v+70*(S-T)) = 720*(rate (early n) (n-k) (n-k-x)*b)+86400*b+
      72*(R*v)+70*(R*(S-T)) := by unfold R; grind
  unfold R T at *
  omega

def scan (n k : Int) : Bool :=
  let m := n-k
  let d := cap n k
  let g := omitted n k
  decide (157 ≤ m ∧ 10 ≤ k ∧ k ≤ 63 ∧ d < (m-6)*(m-12) ∧
      0 ≤ g ∧ g < 7*(m-8-d/m-k-1) ∧ 0 < M n k ∧ 2*M n k < m-8) &&
    (numbers 0 6).all (endpoints n k) &&
    (numbers (M n k+1) (m-9)).all (fun x =>
      decide (d < x*(m-x) ∨ g < (x-2*k-2)*(m-x)) ||
        (rangeOK n k x && costOK n k x))

def test (n k : Int) : Bool :=
  let m := n-k
  decide ((if n ≤ 212 then 161 else 204) ≤ m ∧ 1 ≤ k ∧ 64*(k+4) ≤ 15*(m-4)) ||
    decide (bound n k < minimum n k) || scan n k

def cutoff (n : Int) : Int := if n ≤ 212 then 157 else 161

theorem checked : (numbers 210 227).all (fun n =>
    (numbers 4 (n-cutoff n)).all (test n)) = true := by decide +kernel

theorem classify (n k d g : Int) (hl : 210 ≤ n) (hu : n ≤ 227)
    (hk : 1 ≤ k) (hm : cutoff n ≤ n-k) (h : 4 ≤ k → Cover n k d g) :
    Small (n-k) k ∨ (scan n k = true ∧ d ≤ cap n k ∧ g ≤ omitted n k) := by
  by_cases small : k ≤ 3
  · exact Or.inl (covers_small n k (Or.inl ⟨by omega,small⟩) hk)
  obtain ⟨S,b,v,L,hlo,hg,he,hhi,hv,hJ,hL,hM,hD⟩ := (h (by omega)).count
  have hw : 450 ≤ W n (n-k) := by
    have : 157 ≤ n-k := by unfold cutoff at hm; split at hm <;> omega
    unfold W
    repeat' first | omega | split
  have hb : S ≤ bound n k := eliminate _ _ _ _ _ _ hw hv hJ hL hM
  have ht := List.all_eq_true.mp (List.all_eq_true.mp checked n (belongs hl hu))
    k (belongs (by omega) (by omega))
  unfold test at ht
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
  rcases ht with (yes|no)|good
  · exact Or.inl (by unfold Small; split at yes <;> omega)
  · omega
  · unfold cap omitted
    exact Or.inr ⟨good,by omega,by omega⟩

theorem gap (n k x : Int) (ht : scan n k = true)
    (hd : x*(n-k-x) ≤ cap n k)
    (he : (x-2*k-2)*(n-k-x) ≤ omitted n k)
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

/-- In the nonuniform large-cubic case geometry supplies either an
    intermediate overlap or a closed retained coset. In the latter
    case the outlier charge and the augmented inequality are needed
    before knowing the numerical bounds on outliers or holes. -/
def Large (n : Int) : Prop :=
  ∃ k d g : Int, 1 ≤ k ∧ cutoff n ≤ n-k ∧ ¬ Small (n-k) k ∧
    (4 ≤ k → Cover n k d g) ∧
    ((∃ x : Int, M n k < x ∧ x < n-k-8 ∧ x*(n-k-x) ≤ d ∧
      (x-2*k-2)*(n-k-x) ≤ g ∧ (rangeOK n k x = true → Account n k x)) ∨
     (∃ s r : Int, 0 ≤ s ∧ 0 ≤ r ∧ s*(n-k-8-d/(n-k)-k-1) ≤ g ∧
      Energy (n-k-s) r (M n k) (d-2*s*(n-k-2*s)) ∧ margin (n-k-s) (k+s) r ≤ 0))

theorem exclude_large (n : Int) (lo : 210 ≤ n) (hi : n ≤ 227) : ¬ Large n := by
  rintro ⟨k,d,g,hk,hm,hn,hc,alt⟩
  rcases classify n k d g lo hi hk hm hc with short|⟨ht,hd,hg⟩
  · exact hn short
  rcases alt with ⟨x,hx,hx',h₁,h₂,h₃⟩|⟨s,r,hs,hr,hout,hE,hmargin⟩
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

end OrchardPeak
#print axioms OrchardPeak.exclude
#print axioms OrchardPeak.checked
#print axioms OrchardPeak.classify
#print axioms OrchardPeak.gap
#print axioms OrchardPeak.exclude_large
