import triples.orchard_scale_cost
import triples.orchard_scale_data

/- Price-nine payments at 210..260. Each three-size block has its
   own reference demand and cap on the largest smooth curve. -/
namespace OrchardScale
open OrchardRange (Profile)
open OrchardChains (Piece Box band joined active coverX coverX_sound ints reserveOK residual)
open OrchardMesh (profiles rowOK delta)
open OrchardCredit (H18 loss mixOK net gain)
open OrchardNear (belongs)
set_option maxHeartbeats 320000000
set_option maxRecDepth 64000

def refN (n : Int) : Int := 3*(n/3)+1
def frames : List Int := [211,214,217,220,223,226,229,232,235,238,241,244,247,250,253,256,259]
def second (n a : Int) : Int := (J2 n / 2 - a*(n-a) - 162)/(a-9)
def limit (q : Box) (a : Int) : Int :=
  (ints (q.ref-1) q.last).foldl (fun v n =>
    (ints q.loX q.hiX).foldl (fun w x =>
      max w ((J2 n-2*a*(n-a)-2*residual n a x)/9)) v) 0

def low (n : Int) : Int := if n ≤ 215 then 76 else if n ≤ 224 then 77 else if n ≤ 227 then 80 else if n ≤ 230 then 84 else if n ≤ 245 then 86 else 88
def pivot (n : Int) : Int := if n ≤ 224 then 120 else if n ≤ 227 then 133 else if n ≤ 230 then 136 else if n ≤ 245 then 143 else 148
def startAt (n a : Int) := if pivot n ≤ a then xend n+1 else 33
def key (n a : Int) : Int := if a < low n then 0 else a

/-- At 131 and 132 the ranked model gives a second bound on the
    ratio in the mixed reserve. The price is in hundredths. -/
def rankMix (n a : Int) (r : Piece) : Bool :=
  let z := OrchardAugment.ranked a
  decide (n ≤ 227 ∧ 131 ≤ a ∧ a ≤ 132 ∧ 0 < loss n a ∧
    (100*z-15*r.price)*loss n a ≤ 100*r.reserve*(5*z+15*174))

def sizeOK (q : Box) (a : Int) : Bool :=
  let N := ints (q.ref-1) q.last
  let C := limit q a
  N.all (fun n => decide (min a (min (q.hiX+9) (second n a)) ≤ q.top)) &&
    match profiles.find? (fun z => z.a == a) with
    | none => false
    | some z => q.parts.all (fun r =>
        reserveOK z C r || (decide (q.hiX ≤ 42 ∧ r.tax = 0) && N.all (fun n => mixOK n z r || rankMix n a r)))

def payable (q : Box) : Bool :=
  decide (q.ref ∈ frames ∧ q.last = q.ref+1 ∧ 33 ≤ q.loX ∧ q.loX ≤ q.hiX ∧ q.hiX ≤ 160 ∧
    42 ≤ q.top ∧ q.top ≤ 160) &&
  q.parts.all (fun r => decide (1800 ≤ r.price ∧ r.price ≤ 2700 ∧
    0 ≤ r.reserve ∧ 0 ≤ r.tax)) &&
  (if q.firstA = 0 then
     decide (q.lastA = 0 ∧ q.top = low q.ref-1) &&
       q.parts.all (fun r => decide (r.reserve = 0 ∧ r.tax = 0))
   else
     decide (low q.ref ≤ q.firstA ∧ q.firstA ≤ q.lastA ∧ q.lastA ≤ largest q.ref ∧
       9*q.last < q.firstA*q.firstA) && (ints q.firstA q.lastA).all (sizeOK q))

def shifted (n : Int) : Bool :=
  let N := max n (refN n)
  decide (n ≤ N+delta n ∧
    200*(N*N-45*N+266+gain (refN n))-1800*(19*N-142) ≤
      200*(n*n-45*n+266)-1800*(19*n-142)+(8800+19*1800)*delta n +
      200*OrchardCredit.off n*(n-4-delta n)-200*OrchardCredit.correction n)

theorem shifted_checked : (ints 210 260).all shifted = true := by decide +kernel

theorem first_shift (n p : Int) (hl : 210 ≤ n) (hu : n ≤ 260) (hp : 1800 ≤ p) :
    let N := max n (refN n)
    200*(N*N-45*N+266+gain (refN n))-p*(19*N-142) ≤
      200*(n*n-45*n+266)-p*(19*n-142)+(8800+19*p)*delta n +
      200*OrchardCredit.off n*(n-4-delta n)-200*OrchardCredit.correction n := by
  dsimp only
  have h := List.all_eq_true.mp shifted_checked n (belongs hl hu)
  unfold shifted at h
  dsimp only at h
  obtain ⟨hn,hs⟩ := of_decide_eq_true h
  let N := max n (refN n)
  have hm := Int.mul_nonneg (show 0 ≤ p-1800 by omega) (show 0 ≤ 19*(N+delta n-n) by omega)
  have he : (p-1800)*(19*(N+delta n-n)) =
      p*(19*N-142)-p*(19*n-142)+(8800+19*p)*delta n-
        1800*(19*N-142)+1800*(19*n-142)-(8800+19*1800)*delta n := by grind
  unfold N at *
  omega

def passes (q : Box) : Bool :=
  payable q && (net q).parts.all (rowOK (net q)) && joined (net q) (net q).parts 0

/-- Evaluate each three-size block separately. The membership tests
    below ensure that every box and every actual size has a block. -/
def frameOK (N : Int) : Bool :=
  boxes.all (fun q => decide (q.ref ≠ N) || passes q) &&
    (0 :: ints (low N) (largest N)).all (fun a =>
      coverX a N (N+1) boxes (startAt N a))

theorem refs_checked : boxes.all (fun q => decide (q.ref ∈ frames)) = true := by decide +kernel

theorem mapped : (ints 210 260).all (fun n =>
    decide (refN n ∈ frames ∧ largest (refN n) = largest n ∧ low (refN n) = low n ∧
      pivot (refN n) = pivot n ∧ xend (refN n) = xend n)) = true := by
  decide +kernel

end OrchardScale
#print axioms OrchardScale.first_shift
#print axioms OrchardScale.mapped
#print axioms OrchardScale.refs_checked
