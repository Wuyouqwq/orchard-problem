import triples.orchard_bridge_data
import triples.orchard_branches
import triples.orchard_quarter

/- Simultaneous upper bounds on the same chain count. Each interval
   uses its left endpoint for the bill and its right endpoint for the
   two recognition bounds. -/
namespace OrchardBridge
open OrchardNear (numbers belongs)
open OrchardMesh (Z)
open OrchardAugment (margin)
set_option maxHeartbeats 150000000
set_option maxRecDepth 25000

def cut (n m : Int) :=
  if 44 < n-m then 0
  else if 42 ≤ n-m then (if n ≤ 182 then 92 else 96)
  else max ((m+13)/2) (2*(n-m)+9)
def M (n m : Int) := m-cut n m
def upper (n m : Int) := (cut n m-1)*(m-cut n m+1)-1
def target (n m : Int) := max 0 (upper n m+1-m-F n m)
def omitted (n m : Int) := min (2*f n) ((2*(upper n m-m-F n m))/3)
def L (n m : Int) := Z n m-target n m

def base (n m j : Int) :=
  if m < 136 then 3*A n m+30*target n m+348*j
  else 3*C n m+5586*target n m+61740*j

def due (n m j u w : Int) :=
  let b := max 0 (L n m-u)
  let c := max 0 (2*(L n m-4*j-w)-max 0 (u-L n m))
  base n m j + if m < 136 then 8*b+3*c else 1568*b+441*c

def chain (n m : Int) : List Cap → Int → Bool
  | [], x => decide (0 < base n m x)
  | s::ss, x => decide (x ≤ s.hi ∧ 0 < due n m x s.u s.w) && chain n m ss (s.hi+1)

def retained (n m s : Int) := upper n m-2*s*(m-2*s)
def radius (n m s : Int) :=
  let u := m-s
  (6*retained n m s+4*u*M n m)/(9*(u-M n m))

def endpoints (n m s : Int) : Bool :=
  let u := m-s
  let v := radius n m s
  decide (0 < v ∧ 0 < margin u (n-m+s) 0 ∧ 0 < margin u (n-m+s) v)

def scan (n m : Int) : Bool :=
  let k := n-m
  let d := upper n m
  let g := omitted n m
  decide (d < (m-6)*(m-12) ∧ 0 ≤ g ∧ g < 7*(m-8-d/m-k-1) ∧
    0 < M n m ∧ 2*M n m < m-8) &&
  (numbers 0 6).all (endpoints n m) &&
  (numbers (M n m+1) (m-9)).all (fun x =>
    decide (d < x*(m-x) ∨ g < (x-2*k-2)*(m-x)))

def good (n m : Int) : Bool :=
  decide (4*(n-m)+14 ≤ m) ||
    (chain n m (support m) 0 && (decide (target n m ≤ 0) || scan n m))

def Circles (n : Int) : Prop :=
  ∀ a : Int, 103 ≤ a → a ≤ 155 → 0 < OrchardAugment.base a (n-a)

theorem circles : (numbers 180 191).all (fun n =>
    (numbers 103 155).all (fun a => decide (0 < OrchardAugment.base a (n-a)))) = true := by
  decide +kernel

theorem short {n : Int} (hl : 180 ≤ n) (hu : n ≤ 191) : Circles n := by
  intro a h₁ h₂
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp circles n (belongs hl hu)) a (belongs h₁ h₂))

theorem all_checked : (numbers 180 191).all (fun n =>
    (numbers 115 155).all (good n)) = true := by decide +kernel

theorem checked {n m : Int} (hl : 180 ≤ n) (hu : n ≤ 191) (hm : 115 ≤ m)
    (hn : m < 4*(n-m)+14) :
    chain n m (support m) 0 = true ∧ (target n m ≤ 0 ∨ scan n m = true) := by
  have hg := List.all_eq_true.mp (List.all_eq_true.mp all_checked n (belongs hl hu))
    m (belongs hm (by omega))
  simp only [good, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
  exact hg.resolve_left (by omega)

end OrchardBridge
#print axioms OrchardBridge.all_checked
#print axioms OrchardBridge.short
#print axioms OrchardBridge.checked
