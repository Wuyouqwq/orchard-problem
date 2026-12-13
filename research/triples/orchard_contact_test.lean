import triples.orchard_contact_shape

namespace OrchardCompare
open OrchardNear (numbers belongs)
set_option maxHeartbeats 18000000

def curve (a b d x : Int) := a*x*x+b*x+d
def below (a b d K l h : Int) : Bool :=
  decide (h < l ∨ (curve a b d l < K ∧ curve a b d h < K))

theorem ends {a b d K l h x : Int} (ha : 0 ≤ a)
    (ht : below a b d K l h = true) (hl : l ≤ x) (hh : x ≤ h) : curve a b d x < K := by
  have he := of_decide_eq_true ht
  rcases Int.le_total (a*(x+l)+b) 0 with neg|pos
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x-l by omega) neg
    have eq : curve a b d x-curve a b d l = (x-l)*(a*(x+l)+b) := by unfold curve; grind
    omega
  have hp := Int.mul_le_mul_of_nonneg_left (show x+l ≤ h+x by omega) ha
  have := Int.mul_nonneg (show 0 ≤ h-x by omega) (show 0 ≤ a*(h+x)+b by omega)
  have eq : curve a b d h-curve a b d x = (h-x)*(a*(h+x)+b) := by unfold curve; grind
  omega

def unitPrice (z : Phase) := 21*(den-z.a+z.b)
def firstTest (r : Row) (z : Phase) (l : Int) :=
  let A := unitPrice z
  let p := cost r z
  let K := 4*budget 205 r z
  decide (1 < r.kind) || (below A (2*A-4*p) 0 K l z.hi &&
    below 0 (4*A*small r-4*p) 0 K l z.hi)

def itemTest (r : Row) (z : Phase) (l i : Int) :=
  let A := unitPrice z
  let p := cost r z
  let K := 2*budget 205 r z
  let L := max 0 (l-i)
  let H := z.hi-i
  let b := 2*net r z i (raw r i r.old) (raw r i r.whole)
  if r.kind ≤ 1 then
    below A (-(2*p)) (b+3*A) K L (min i H) &&
    below 0 (2*A*small r-2*p) b K L (min i H)
  else
    below A (-(2*p)) (b+3*A) K L (min H (2*rest r)) &&
    below 0 (2*A*rest r-2*p) b K (max L (2*rest r)) H

def check (r : Row) (z : Phase) (l : Int) :=
  valid r.l z && firstTest r z l && (numbers 0 z.hi).all (itemTest r z l)

variable {r : Row} {z : Phase} {l j w u i t : Int}

theorem pos (hz : valid r.l z = true) : 0 ≤ unitPrice z := by
  have := of_decide_eq_true hz
  unfold unitPrice
  omega

theorem useCredit {x y q d : Int} (hz : valid r.l z = true)
    (hw : q*w ≤ q*x+d) (hu : q*u ≤ q*y+d) :
    q*credit z w u ≤ q*credit z x y+unitPrice z*d := by
  obtain ⟨_,_,ha,hb,_⟩ := of_decide_eq_true hz
  have hw' := Int.mul_nonneg (show 0 ≤ den-z.a by omega) (show 0 ≤ q*x+d-q*w by omega)
  have hu' := Int.mul_nonneg hb (show 0 ≤ q*y+d-q*u by omega)
  have eq : q*credit z x y+unitPrice z*d-q*credit z w u =
      21*((den-z.a)*(q*x+d-q*w)+z.b*(q*y+d-q*u)) := by unfold credit unitPrice; grind
  omega

theorem flat {j w u : Int} (hz : valid r.l z = true) (ht : firstTest r z l = true)
    (hj : l ≤ j) (hh : j ≤ z.hi) (hlo : r.kind ≤ 1)
    (hw : 4*w ≤ height (small r) j*j) (hu : 4*u ≤ height (small r) j*j) :
    net r z j w u < budget 205 r z := by
  have h := useCredit (x:=0) (y:=0) (q:=4) (w:=w) (u:=u)
    (d:=height (small r) j*j) hz (by omega) (by omega)
  have h₀ : credit z 0 0 = 0 := by unfold credit; grind
  have h₁ := (Bool.or_eq_true_iff.mp ht).resolve_left (by simp [show ¬1 < r.kind by omega])
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h₁
  have a := ends (pos hz) ha hj hh
  have b := ends (Int.le_refl 0) hb hj hh
  have eq : unitPrice z*(height (small r) j*j)-4*(cost r z*j) =
      curve (unitPrice z) (2*unitPrice z-4*cost r z) 0 j ∨
      unitPrice z*(height (small r) j*j)-4*(cost r z*j) =
      curve 0 (4*unitPrice z*small r-4*cost r z) 0 j := by
    unfold height curve
    rcases Int.le_total (j+2) (4*small r) with x|x
    · right; rw [Int.max_eq_right x]; grind
    left; rw [Int.max_eq_left x]; grind
  unfold net
  omega

theorem residual_bound (hz : valid r.l z = true) (hi : itemTest r z l i = true)
    (ht : 0 ≤ t) (hj : l ≤ i+t) (hh : i+t ≤ z.hi) (hr : r.kind ≤ 1 → t ≤ i) :
    2*net r z i (raw r i r.old) (raw r i r.whole) + unitPrice z*residual r t -
      2*(cost r z*t) < 2*budget 205 r z := by
  let A := unitPrice z
  let p := cost r z
  let b := 2*net r z i (raw r i r.old) (raw r i r.whole)
  have quad : b+A*(t*t+3)-2*(p*t)=curve A (-(2*p)) (b+3*A) t := by unfold curve; grind
  have line (c : Int) : b+A*(2*c*t)-2*(p*t)=curve 0 (2*A*c-2*p) b t := by unfold curve; grind
  change b+A*residual r t-2*(p*t) < _
  have ht' : max 0 (l-i) ≤ t := by omega
  have hh' : t ≤ z.hi-i := by omega
  unfold residual
  by_cases low : r.kind ≤ 1
  · unfold itemTest at hi
    dsimp only at hi
    rw [ite_eq_left low] at hi ⊢
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hi
    have ht'' : t ≤ min i (z.hi-i) := by omega
    rcases Int.le_total (2*small r*t) (t*t+3) with h|h
    · rw [Int.max_eq_left h,quad]
      exact ends (pos hz) ha ht' ht''
    rw [Int.max_eq_right h,line]
    exact ends (Int.le_refl 0) hb ht' ht''
  unfold itemTest at hi
  dsimp only at hi
  rw [ite_eq_right low] at hi ⊢
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hi
  split
  · rw [quad]
    exact ends (pos hz) ha ht' (by omega)
  rw [line]
  exact ends (Int.le_refl 0) hb (by omega) hh'

theorem interval (hc : check r z l = true) (hj : l ≤ j) (hh : j ≤ z.hi) (h : Model r j w u) :
    net r z j w u < budget 205 r z := by
  obtain ⟨hf,hs⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hz,hf⟩ := Bool.and_eq_true_iff.mp hf
  rcases shape h with ⟨hl,hw,hu⟩|⟨i,t,hi,ht,rfl,hr,hw,hu⟩
  · exact flat hz hf hj hh hl hw hu
  have hx := List.all_eq_true.mp hs i (belongs hi (by omega))
  have a := residual_bound hz hx ht hj hh hr
  have b := useCredit hz hw hu
  unfold net at *
  rw [Int.mul_add (cost r z)]
  omega

end OrchardCompare
#print axioms OrchardCompare.ends
#print axioms OrchardCompare.interval
