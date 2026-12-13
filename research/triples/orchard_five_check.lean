import triples.orchard_five_cost

/- The first endpoint is zero. Every next interval starts no later
   than the preceding endpoint. The last covers the remaining budget. -/
namespace OrchardFive
open OrchardBlend (Block Slice band)
open OrchardNear (numbers belongs)
set_option maxHeartbeats 980000000
set_option maxRecDepth 55000

def joined (b : Block) : List Slice → Int → Bool
  | [], _ => false
  | s::xs, x => decide (s.lo ≤ x) &&
    (OrchardRange.reaches b.last (band b s) || joined b xs s.hi)

def valid (b : Block) : Bool :=
  decide (b.first ≤ b.last ∧ (b.low=0 ∨ (18 ≤ b.low ∧ 9*b.last < b.low*b.low))) &&
  b.rows.all (goodRow b) && joined b b.rows 0

def accepts (n m : Int) (b : Block) : Bool :=
  decide (b.first ≤ n ∧ n ≤ b.last ∧ b.low ≤ m ∧ m ≤ b.high) &&
  b.rows.all (deal b n m)

theorem certified : blocks.all valid = true := by decide +kernel

theorem covered : (numbers 180 191).all (fun n =>
    (numbers 0 114).all (fun m => blocks.any (accepts n m))) = true := by decide +kernel

end OrchardFive
#print axioms OrchardFive.certified
#print axioms OrchardFive.covered
