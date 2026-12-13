import triples.orchard_fan_data
import triples.orchard_scalar
import triples.orchard_deep_cut_scan

/- Closed interval certificates. All evaluations here use kernel reduction.
   The prices of the star inequalities are s.price. The auxiliary slope
   in Band is free since the incidence bound is tested at b.last alone. -/
namespace OrchardFan
open OrchardRange (Band Profile)
open OrchardDeepCut (numbers belongs)
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000000

def band (b : Block) (s : Slice) : Band :=
  ⟨b.last,b.last,b.low,b.high,0,b.top,s.lo,s.hi,-400000,
    b.last*b.last-45*b.last+266+2000*(19*b.last-142)-s.need⟩

def profile (z : Int × Int) : Profile := ⟨z.1,0,[(0,z.2)]⟩
def profiles (s : Slice) : List Profile := s.rates.map profile

def goodRow (b : Block) (s : Slice) : Bool :=
  decide (44 ≤ s.price ∧ s.price ≤ 96 ∧ 0 < s.need ∧ 0 < OrchardRange.deriv (band b s)) &&
    s.rates.all (fun z => decide (9 < z.1) && OrchardRange.valid (band b s) (profile z))

def joined (b : Block) : List Slice → Int → Bool
  | [], _ => false
  | s::xs, x => decide (s.lo ≤ x) &&
    (OrchardRange.reaches b.last (band b s) || joined b xs s.hi)

def valid (b : Block) : Bool :=
  decide (b.low=0 ∨ (18 ≤ b.low ∧ 9*b.last < b.low*b.low)) &&
  b.rows.all (goodRow b) && joined b b.rows 0

def inRange (n : Int) (b : Block) : Bool := decide (b.first ≤ n ∧ n ≤ b.last)
def top (n m : Int) (b : Block) := if b.low=0 then m else min m (n-m+9)
def handles (n m : Int) (b : Block) : Bool :=
  decide (b.low ≤ m ∧ m ≤ b.high ∧ top n m b ≤ b.top)

def window (n : Int) : Bool :=
  let active := blocks.filter (inRange n)
  (numbers 0 ((4*n+13)/5)).all (fun m => active.any (handles n m))

theorem certified : blocks.all valid = true := by decide +kernel
theorem covered : (numbers 120 179).all window = true := by decide +kernel

theorem locate {n m : Int} (hl : 120 ≤ n) (hu : n ≤ 179)
    (hm : 0 ≤ m) (ht : m < 4*(n-m)+14) :
    ∃ b ∈ blocks, inRange n b = true ∧ handles n m b = true := by
  have h := List.all_eq_true.mp covered n (belongs hl hu)
  obtain ⟨b,hb,hh⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp h m (belongs hm (show m ≤ (4*n+13)/5 by omega)))
  obtain ⟨ha,hc⟩ := List.mem_filter.mp hb
  exact ⟨b,ha,hc,hh⟩

end OrchardFan
#print axioms OrchardFan.certified
#print axioms OrchardFan.covered
#print axioms OrchardFan.locate
