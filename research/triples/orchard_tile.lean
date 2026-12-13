import triples.orchard_tile_data
import triples.orchard_scale_core
import triples.orchard_trade

/- A separate three-size frame. All payments, scalar intervals and
   joins are checked here without rebuilding any older frame. -/
namespace OrchardTile
open OrchardRange (Profile)
open OrchardChains (Piece Box band joined active coverX coverX_sound ints reserveOK residual)
open OrchardMesh (profiles rowOK delta Z)
open OrchardScale (limit second)
open OrchardNear (belongs)
set_option maxHeartbeats 200000000
set_option maxRecDepth 64000

def startAt (a : Int) : Int := if 109 ≤ a then 43 else 33
def key (a : Int) : Int := if a < 76 then 0 else a
def loss (n a : Int) := 12*Z n a-7*OrchardTrade.H n
def gain : Int := 42*(205-4)-108
def adjust (r : Piece) : Piece := {r with reserve := r.reserve-gain}
def net (q : Box) : Box := {q with parts := q.parts.map adjust}

def mixOK (n : Int) (z : Profile) (r : Piece) : Bool :=
  decide (0 < loss n z.a) && z.hull.all (fun h =>
    decide ((100*h.2-r.price*h.1)*loss n z.a ≤ 100*r.reserve*(5*h.2+174*h.1)))

def sizeOK (q : Box) (a : Int) : Bool :=
  let N := ints (q.ref-1) q.last
  let C := limit q a
  N.all (fun n => decide (min a (min (q.hiX+9) (second n a)) ≤ q.top)) &&
    match profiles.find? (fun z => z.a == a) with
    | none => false
    | some z => q.parts.all (fun r =>
        reserveOK z C r || (decide (q.hiX ≤ 42 ∧ r.tax = 0) && N.all (fun n => mixOK n z r)))

def payable (q : Box) : Bool :=
  decide (q.ref = 205 ∧ q.last = q.ref+1 ∧ 33 ≤ q.loX ∧ q.loX ≤ q.hiX ∧ q.hiX ≤ 160 ∧
    42 ≤ q.top ∧ q.top ≤ 160) &&
  q.parts.all (fun r => decide (1800 ≤ r.price ∧ r.price ≤ 2700 ∧
    0 ≤ r.reserve ∧ 0 ≤ r.tax)) &&
  (if q.firstA = 0 then
     decide (q.lastA = 0 ∧ q.top = 76-1) &&
       q.parts.all (fun r => decide (r.reserve = 0 ∧ r.tax = 0))
   else
     decide (76 ≤ q.firstA ∧ q.firstA ≤ q.lastA ∧ q.lastA ≤ 127 ∧
       9*q.last < q.firstA*q.firstA) && (ints q.firstA q.lastA).all (sizeOK q))

def shifted (n : Int) : Bool :=
  let N := max n 205
  decide (n ≤ N+delta n ∧
    200*(N*N-45*N+266+gain)-1800*(19*N-142) ≤
      200*(n*n-45*n+266)-1800*(19*n-142)+(8800+19*1800)*delta n +
      200*42*(n-4-delta n)-200*108)

theorem shifted_checked : (ints 204 206).all shifted = true := by decide +kernel

theorem first_shift (n p : Int) (hl : 204 ≤ n) (hu : n ≤ 206) (hp : 1800 ≤ p) :
    let N := max n 205
    200*(N*N-45*N+266+gain)-p*(19*N-142) ≤
      200*(n*n-45*n+266)-p*(19*n-142)+(8800+19*p)*delta n +
      200*42*(n-4-delta n)-200*108 := by
  dsimp only
  have h := List.all_eq_true.mp shifted_checked n (belongs hl hu)
  unfold shifted at h
  dsimp only at h
  obtain ⟨hn,hs⟩ := of_decide_eq_true h
  let N := max n 205
  have hm := Int.mul_nonneg (show 0 ≤ p-1800 by omega) (show 0 ≤ 19*(N+delta n-n) by omega)
  have he : (p-1800)*(19*(N+delta n-n)) =
      p*(19*N-142)-p*(19*n-142)+(8800+19*p)*delta n-
        1800*(19*N-142)+1800*(19*n-142)-(8800+19*1800)*delta n := by grind
  unfold N at *
  omega

def initial (q : Box) : Int := if q.firstA = 0 then 31000 else 0

def passes (q : Box) : Bool :=
  payable q && (net q).parts.all (rowOK (net q)) && joined (net q) (net q).parts (initial q)

theorem complete : boxes.all passes = true := by decide +kernel

theorem covered : (0 :: ints 76 127).all (fun a =>
    coverX a 205 206 boxes (startAt a)) = true := by decide +kernel

theorem box_checked (q : Box) (hq : q ∈ boxes) :
    (payable q = true ∧ (net q).parts.all (rowOK (net q)) = true) ∧
      joined (net q) (net q).parts (initial q) = true := by
  have ht := List.all_eq_true.mp complete q hq
  simpa only [passes, Bool.and_eq_true] using ht

theorem payments_checked : boxes.all payable = true :=
  List.all_eq_true.mpr (fun q hq => (box_checked q hq).1.1)
theorem rows_checked : boxes.all (fun q => (net q).parts.all (rowOK (net q))) = true :=
  List.all_eq_true.mpr (fun q hq => (box_checked q hq).1.2)
theorem joins_checked : boxes.all (fun q => joined (net q) (net q).parts (initial q)) = true :=
  List.all_eq_true.mpr (fun q hq => (box_checked q hq).2)

theorem place (A x : Int) (ha : A ≤ 127) (hx : 33 ≤ x) (hy : x ≤ 160)
    (hs : ¬ (109 ≤ A ∧ x ≤ 42)) :
    ∃ q ∈ boxes, active q (key A) 205 206 = true ∧
        q.loX ≤ x ∧ x ≤ q.hiX ∧ q.ref = 205 ∧ q.last = 206 ∧ payable q = true := by
  have scan : coverX (key A) 205 206 boxes (startAt (key A)) = true := by
    apply List.all_eq_true.mp covered
    unfold key
    split
    · exact List.mem_cons_self
    · exact List.mem_cons.mpr (Or.inr (belongs (by omega) (by omega)))
  have he : startAt (key A) ≤ x := by
    unfold startAt key
    split <;> split <;> omega
  obtain ⟨q,hq,h₁,h₂,h₃⟩ := coverX_sound _ _ _ _ hy boxes _ he scan
  have hh := h₁
  unfold active at hh
  have eq := of_decide_eq_true hh
  exact ⟨q,hq,h₁,h₂,h₃,by omega,by omega,List.all_eq_true.mp payments_checked q hq⟩

theorem inconsistent (q : Box) (n T c : Int) (hq : q ∈ boxes)
    (hn : q.ref ≤ n) (hi : n ≤ q.last) (hc : 0 < c) (ht : initial q*c ≤ T) :
    ¬ OrchardMesh.Accounts (net q) n T c := by
  intro h
  exact OrchardMesh.conflict (net q) n T c (List.all_eq_true.mp rows_checked q hq)
    hn hi hc h _ (fun _ hx => hx) (initial q) (List.all_eq_true.mp joins_checked q hq) ht

end OrchardTile
#print axioms OrchardTile.payments_checked
#print axioms OrchardTile.rows_checked
#print axioms OrchardTile.place
#print axioms OrchardTile.inconsistent
#print axioms OrchardTile.first_shift
#print axioms OrchardTile.complete
#print axioms OrchardTile.covered
