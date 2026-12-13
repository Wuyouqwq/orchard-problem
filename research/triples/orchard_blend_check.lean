import triples.orchard_blend_cost

/- The first endpoint is zero. Every next interval starts no later
   than the preceding endpoint. The last covers the remaining budget. -/
namespace OrchardBlend
open OrchardNear (numbers belongs)
set_option maxHeartbeats 720000000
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

theorem covered : (numbers 192 203).all (fun n =>
    (numbers 0 124).all (fun m => blocks.any (accepts n m))) = true := by decide +kernel

end OrchardBlend
#print axioms OrchardBlend.certified
#print axioms OrchardBlend.covered
