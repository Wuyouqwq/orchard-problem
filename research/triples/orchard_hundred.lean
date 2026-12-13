import triples.orchard_rays
import triples.orchard_branches

/- The cheap cover yields either an immediate contradiction or the
   single translation cutoff 100, with the same gap at all sizes. -/
namespace OrchardHundred
open OrchardNear (numbers belongs E)
open OrchardAugment (margin ranked)
open OrchardLosses (Small)
open OrchardDensity (Energy energy)
open OrchardSupport (U)
open OrchardWindow (Classes small large tail other extra)
open OrchardMesh (Z)
open OrchardLots (fits estimate ordinary)
open OrchardRays (Ledger payment cash)
set_option maxHeartbeats 260000000
set_option maxRecDepth 18000

def Short (n : Int) : Prop :=
  ∀ a : Int, 110 ≤ a → a ≤ 168 → 0 < OrchardAugment.base a (n-a)

theorem short_checked : (numbers 192 203).all (fun n =>
    (numbers 110 168).all (fun a => decide (0 < OrchardAugment.base a (n-a)))) = true := by
  decide +kernel

theorem short {n : Int} (hl : 192 ≤ n) (hu : n ≤ 203) : Short n := by
  intro a h₁ h₂
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp short_checked n (belongs hl hu)) a (belongs h₁ h₂))

def upper (m : Int) := 99*(m-99)-1
def M (m : Int) := m-100
def omitted (n m : Int) := min (E n) ((2*(upper m-m-U n m)+E n)/3)
def target (n m : Int) :=
  if 148 ≤ m && n-m ≤ 45 then max 0 (upper m+1-m-U n m+E n/2) else 0
def B (n m : Int) := cash n m (target n m)/10800
def budget (n m : Int) := (360*(Z n m-target n m)-cash n m (target n m)-1)/360
def pad (m : Int) := max m 128

def tests (n m : Int) : Bool :=
  let j := B n m
  let d := budget n m
  let a := pad m
  let r := ranked (a+4)
  decide (extra a true ≤ d ∧ other a ≤ r ∧ tail a true ≤ r) &&
  fits false r r j d &&
  fits true (small a true) (other a) j d &&
  fits true (large a true) (tail a true) j d

theorem use_classes {n m j u : Int} (h : tests n m = true)
    (hc : Classes (pad m) j u true) (hb : j ≤ B n m) :
    u ≤ 30*j+budget n m := by
  obtain ⟨h,h₃⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,h₁⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hd,hq,hr⟩ := of_decide_eq_true h
  rcases hc _ hd with hm|hm|hm
  · exact ordinary h₁ hm hb
  · exact estimate h₁ h₂ hq hm hb
  exact estimate h₁ h₃ hr hm hb

def retained (m s : Int) := upper m-2*s*(m-2*s)
def rad (m s : Int) :=
  let u := m-s
  (6*retained m s+4*u*M m)/(9*(u-M m))
def endpoints (n m s : Int) : Bool :=
  let u := m-s
  let v := rad m s
  decide (0 < v ∧ 0 < margin u (n-m+s) 0 ∧ 0 < margin u (n-m+s) v)

def scan (n m : Int) : Bool :=
  let k := n-m
  let d := upper m
  let g := omitted n m
  decide (148 ≤ m ∧ k ≤ 45 ∧ d < (m-6)*(m-12) ∧
      0 ≤ g ∧ g < 7*(m-8-d/m-k-1) ∧ 0 < M m ∧ 2*M m < m-8) &&
    (numbers 0 6).all (endpoints n m) &&
    (numbers (M m+1) (m-9)).all (fun x =>
      decide (d < x*(m-x) ∨ g < (x-2*k-2)*(m-x)))

def good (n m : Int) : Bool :=
  (decide (161 ≤ m ∧ 64*(n-m+4) ≤ 15*(m-4))) ||
    (tests n m && (decide (target n m ≤ 0) || scan n m))

theorem batch192 : (numbers 125 168).all (good 192) = true := by decide +kernel
theorem batch193 : (numbers 125 168).all (good 193) = true := by decide +kernel
theorem batch194 : (numbers 125 168).all (good 194) = true := by decide +kernel
theorem batch195 : (numbers 125 168).all (good 195) = true := by decide +kernel
theorem batch196 : (numbers 125 168).all (good 196) = true := by decide +kernel
theorem batch197 : (numbers 125 168).all (good 197) = true := by decide +kernel
theorem batch198 : (numbers 125 168).all (good 198) = true := by decide +kernel
theorem batch199 : (numbers 125 168).all (good 199) = true := by decide +kernel
theorem batch200 : (numbers 125 168).all (good 200) = true := by decide +kernel
theorem batch201 : (numbers 125 168).all (good 201) = true := by decide +kernel
theorem batch202 : (numbers 125 168).all (good 202) = true := by decide +kernel
theorem batch203 : (numbers 125 168).all (good 203) = true := by decide +kernel

theorem checked {n m : Int} (hl : 192 ≤ n) (hu : n ≤ 203) (hm : 125 ≤ m)
    (hk : 1 ≤ n-m) (hn : ¬ Small m (n-m)) :
    tests n m = true ∧ (target n m ≤ 0 ∨ scan n m = true) := by
  unfold Small at hn
  have hb : m ≤ 168 := by omega
  have hc : good n m = true := by
    have mem := belongs hm hb
    rcases (show n=192 ∨ n=193 ∨ n=194 ∨ n=195 ∨ n=196 ∨ n=197 ∨ n=198 ∨ n=199 ∨ n=200 ∨ n=201 ∨ n=202 ∨ n=203 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact List.all_eq_true.mp batch192 m mem
    · exact List.all_eq_true.mp batch193 m mem
    · exact List.all_eq_true.mp batch194 m mem
    · exact List.all_eq_true.mp batch195 m mem
    · exact List.all_eq_true.mp batch196 m mem
    · exact List.all_eq_true.mp batch197 m mem
    · exact List.all_eq_true.mp batch198 m mem
    · exact List.all_eq_true.mp batch199 m mem
    · exact List.all_eq_true.mp batch200 m mem
    · exact List.all_eq_true.mp batch201 m mem
    · exact List.all_eq_true.mp batch202 m mem
    · exact List.all_eq_true.mp batch203 m mem
  simp only [good,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact hc.resolve_left (by omega)

end OrchardHundred
#print axioms OrchardHundred.checked
