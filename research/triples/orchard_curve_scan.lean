import triples.orchard_curve_data
import triples.orchard_fan_exclude

/- Closed intervals, funding at exact rational prices, and cut losses. -/
namespace OrchardCurve
open OrchardFan (Block Slice valid inRange handles)
open OrchardDeepCut (f numbers belongs certify)
open OrchardFibre (last)
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000000

def combined (p : Int) := (rates p).x + 4*(rates p).e
def numerator (n p : Int) :=
  16*n*(n-1)*(rates p).den-(32*(rates p).den+combined p)*f n+12*(rates p).e
def revenue (n p : Int) := numerator n p / (rates p).den

def Offered (p : Int) : Prop :=
  0 < (rates p).den ∧ 0 ≤ (rates p).e ∧ 0 < 32*(rates p).den+combined p

instance (p : Int) : Decidable (Offered p) := by unfold Offered; infer_instance

def funded (b : Block) : Bool :=
  (numbers b.first b.last).all (fun n =>
    b.rows.all (fun s => decide (Offered s.price ∧ s.need ≤ revenue n s.price)))

def window (n : Int) : Bool :=
  let active := blocks.filter (inRange n)
  (numbers 0 (last n)).all (fun m => active.any (handles n m))

def cuts (n : Int) : Bool :=
  (numbers ((3*n+3)/4) (last n)).all (fun m =>
    certify n m (n-m) (saving n m))

theorem reserves : blocks.all funded = true := by decide +kernel
theorem certified : blocks.all valid = true := by decide +kernel
theorem covered : (numbers first 89).all window = true := by decide +kernel
theorem restored : (numbers first 89).all cuts = true := by decide +kernel

theorem enough_for {n : Int} {b : Block} {s : Slice} (hb : b ∈ blocks)
    (hn : inRange n b = true) (hs : s ∈ b.rows) :
    Offered s.price ∧ s.need ≤ revenue n s.price := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true hn
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp reserves b hb) n (belongs hl hu)) s hs)

theorem locate {n m : Int} (hl : first ≤ n) (hu : n ≤ 89)
    (hm : 0 ≤ m) (ht : m ≤ last n) :
    ∃ b ∈ blocks, inRange n b = true ∧ handles n m b = true := by
  have h := List.all_eq_true.mp covered n (belongs hl hu)
  obtain ⟨b,hb,hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp h m (belongs hm ht))
  obtain ⟨ha,hc⟩ := List.mem_filter.mp hb
  exact ⟨b,ha,hc,hh⟩

theorem savings_bound {n m W : Int} (hw : 0 ≤ W)
    (hi : 3*(n-m) ≤ m → OrchardDeepCut.Input n m (n-m) W) :
    (saving n m).w ≤ W := by
  by_cases hr : first ≤ n ∧ n ≤ 89 ∧ 3*(n-m) ≤ m ∧ m ≤ last n
  · obtain ⟨hl,hu,hm,hc⟩ := hr
    have h := List.all_eq_true.mp (List.all_eq_true.mp restored n (belongs hl hu))
      m (belongs (by omega) hc)
    have h₀ : 71 ≤ first := by decide
    exact OrchardDeepCut.from_row (by omega) (by omega) h (hi hm)
  unfold saving
  rw [ite_eq_right hr]
  exact hw

end OrchardCurve
#print axioms OrchardCurve.reserves
#print axioms OrchardCurve.certified
#print axioms OrchardCurve.covered
#print axioms OrchardCurve.restored
#print axioms OrchardCurve.locate
#print axioms OrchardCurve.savings_bound
