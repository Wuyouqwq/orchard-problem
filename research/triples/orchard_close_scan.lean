import triples.orchard_close_data
import triples.orchard_fan_exclude

/- Closed interval, price and translation scans. The new charges use
   sixteenths just as in OrchardFan. Only the top size varies by n. -/
namespace OrchardClose
open OrchardFan (Block Slice valid inRange handles)
open OrchardDeepCut (f numbers belongs certify)
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000000

/-- On a complete closed grid of h originals the flex count is z.
    Six times the number of internal triples is at most h(h-3)+2z,
    at most h-z tangents supply a two-internal triple, and each
    remaining triple uses an exterior pair. -/
theorem circle_bound {n h k z a b c T : Int}
    (hn : n=h+k) (hk : 9 ≤ k) (hz : 0 ≤ z)
    (ha : 6*a ≤ h*(h-3)+2*z) (hb : b ≤ h-z) (hc : 2*c ≤ k*(k-1))
    (ht : T ≤ a+b+c) (hv : n*(n-1)-2*f n ≤ 6*T) : h ≤ (n+3)/2 := by
  apply Int.le_of_not_gt
  intro hlarge
  have hp := Int.mul_nonneg (show 0 ≤ k-3 by omega) (show 0 ≤ h-k-4 by omega)
  have eq : n*(n-1)-2*(n-4)-(h*(h-3)+6*h+3*(k*(k-1))) =
      2*((k-3)*(h-k-4)+k-8) := by rw [hn]; grind
  unfold f at hv
  split at hv <;> omega

def combined (p : Int) := (rates p).1 + 4*(rates p).2
def revenue (n p : Int) := 16*n*(n-1) - (32+combined p)*f n + 12*(rates p).2

def prices (p : Int) : Bool :=
  decide (0 ≤ (rates p).2 ∧ 0 < 32+combined p)

def funded (b : Block) : Bool :=
  (numbers b.first b.last).all (fun n =>
    b.rows.all (fun s => decide (s.need ≤ revenue n s.price)))

def window (n : Int) : Bool :=
  let active := blocks.filter (inRange n)
  (numbers 0 (last n)).all (fun m => active.any (handles n m))

def cuts (n : Int) : Bool :=
  (numbers ((3*n+3)/4) (last n)).all (fun m =>
    certify n m (n-m) (saving n m))

theorem positive : (numbers 44 96).all prices = true := by decide +kernel
theorem reserves : blocks.all funded = true := by decide +kernel
theorem certified : blocks.all valid = true := by decide +kernel
theorem covered : (numbers first 119).all window = true := by decide +kernel
theorem restored : (numbers first 119).all cuts = true := by decide +kernel

theorem enough_for {n : Int} {b : Block} {s : Slice} (hb : b ∈ blocks)
    (hn : inRange n b = true) (hs : s ∈ b.rows) : s.need ≤ revenue n s.price := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true hn
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp reserves b hb) n (belongs hl hu)) s hs)

theorem locate {n m : Int} (hl : first ≤ n) (hu : n ≤ 119)
    (hm : 0 ≤ m) (ht : m ≤ last n) :
    ∃ b ∈ blocks, inRange n b = true ∧ handles n m b = true := by
  have h := List.all_eq_true.mp covered n (belongs hl hu)
  obtain ⟨b,hb,hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp h m (belongs hm ht))
  obtain ⟨ha,hc⟩ := List.mem_filter.mp hb
  exact ⟨b,ha,hc,hh⟩

theorem savings_bound {n m W : Int} (hw : 0 ≤ W)
    (hi : 3*(n-m) ≤ m → OrchardDeepCut.Input n m (n-m) W) :
    (saving n m).w ≤ W := by
  by_cases hr : first ≤ n ∧ n ≤ 119 ∧ 3*(n-m) ≤ m ∧ m ≤ last n
  · obtain ⟨hl,hu,hm,hc⟩ := hr
    have h := List.all_eq_true.mp (List.all_eq_true.mp restored n (belongs hl hu))
      m (belongs (by omega) hc)
    have h₀ : 71 ≤ first := by decide
    exact OrchardDeepCut.from_row (by omega) (by omega) h (hi hm)
  unfold saving
  rw [ite_eq_right hr]
  exact hw

end OrchardClose
#print axioms OrchardClose.circle_bound
#print axioms OrchardClose.positive
#print axioms OrchardClose.reserves
#print axioms OrchardClose.certified
#print axioms OrchardClose.covered
#print axioms OrchardClose.restored
#print axioms OrchardClose.locate
#print axioms OrchardClose.savings_bound
