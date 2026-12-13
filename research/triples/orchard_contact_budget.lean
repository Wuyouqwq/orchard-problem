import triples.orchard_contact_classes

namespace OrchardWindow
open OrchardNear (numbers belongs E)
open OrchardSupport (upper U omitted)
open OrchardAugment (ranked)
open OrchardJoint (P)
open OrchardMesh (Z)
open OrchardLots (Family Together fits estimate ordinary)
set_option maxHeartbeats 280000000
set_option maxRecDepth 12000

def Short (n : Int) : Prop :=
  ∀ u : Int, 110 ≤ u → u ≤ 185 → 0 < OrchardAugment.base u (n-u)

theorem short_checked : (numbers 204 206).all (fun n =>
    (numbers 110 185).all (fun u => decide (0 < OrchardAugment.base u (n-u)))) = true := by
  decide +kernel

theorem short {n : Int} (hl : 204 ≤ n) (hu : n ≤ 206) : Short n := by
  intro u h₁ h₂
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp short_checked n (belongs hl hu)) u (belongs h₁ h₂))

/-- W counts the loss from Z. R counts ordered same-side defect pairs,
    O is the pure exterior count and D the slack in the defect bound.
    b is a number of paths in the cheaper cover. -/
def Ledger (n m W g b v L u : Int) : Prop :=
  ∃ R O D t Y : Int, 0 ≤ g ∧ g ≤ R ∧ R ≤ E n ∧ 0 ≤ O ∧ 0 ≤ D ∧
    2*W=3*R+2*O+2*D ∧ L+W=Z n m ∧
    0 ≤ b ∧ 0 ≤ v ∧ OrchardContact.Tally L u t v Y ∧
    720*b+72*v+18*Y+90*O+85*R+6570*D ≤ 10*P n m

def cash (n m w : Int) :=
  min (3*P n m-17*w) (3*P n m-27*w+15*E n)

theorem payment {n m W g b v L u t : Int} (h : Ledger n m W g b v L u)
    (ht : t ≤ W) :
    0 ≤ b ∧ 0 ≤ v ∧ Z n m ≤ W+u+3*v ∧
    2160*b+216*v+170*(W-t) ≤ 10*cash n m t := by
  obtain ⟨R,O,D,j,Y,hg,hr,hE,hO,hD,hW,hL,hb,hv,hc,hp⟩ := h
  have hw := OrchardContact.whole hc
  obtain ⟨_,_,_,_,_⟩ := hc.counts
  unfold cash
  omega

def target (n m : Int) (full : Bool) :=
  if m < 153 then (if full then 330 else 0)
  else upper n m+1-m-U n m+E n/2

def B (n m : Int) (full : Bool) := cash n m (target n m full)/216
def budget (n m : Int) (full : Bool) :=
  let t := target n m full
  (36*(Z n m-t)-5*cash n m t-1)/36

def small (m : Int) (full : Bool) : Int := if m=128 && !full then 675 else 885
def large (m : Int) (full : Bool) : Int :=
  if m=128 && !full then 1013 else (33*(m/2)-39)/2
def tail (m : Int) (full : Bool) : Int :=
  if m=128 && !full then 765 else if m ≤ 163 then 900 else 960
def other (m : Int) := ranked (max 130 (m-4))
def extra (m : Int) (full : Bool) :=
  3*(m/2)*(m/2-33)+(if m=128 && !full then 240 else 270)

def tests (n m : Int) (full : Bool) : Bool :=
  let j := B n m full
  let d := budget n m full
  let r := ranked (m+4)
  decide (extra m full ≤ d ∧ other m ≤ r ∧ tail m full ≤ r ∧
    (full = true → 330 ≤ Z n m-12096)) &&
  fits false r r j d &&
  fits true (small m full) (other m) j d &&
  fits true (large m full) (tail m full) j d

def good (n m : Int) := tests n m false && (m != 128 || tests n m true)

theorem check204 : (numbers 128 170).all (good 204) = true := by decide +kernel
theorem check205 : (numbers 128 170).all (good 205) = true := by decide +kernel
theorem check206 : (numbers 128 170).all (good 206) = true := by decide +kernel

theorem checked {n m : Int} (hl : 204 ≤ n) (hu : n ≤ 206)
    (lo : 128 ≤ m) (hi : m ≤ 170) {full : Bool} (hf : full = true → m=128) :
    tests n m full = true := by
  have h : good n m = true := by
    rcases (show n=204 ∨ n=205 ∨ n=206 by omega) with rfl|rfl|rfl
    · exact List.all_eq_true.mp check204 m (belongs lo hi)
    · exact List.all_eq_true.mp check205 m (belongs lo hi)
    exact List.all_eq_true.mp check206 m (belongs lo hi)
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  cases full
  · exact h₁
  have := hf rfl
  simpa [this] using h₂

/-- Geometry supplies the same estimates for every allowance above
    the price-30 cutoff. Only one complete pair can be active. -/
def Classes (m b u : Int) (full : Bool) :=
  ∀ d : Int, extra m full ≤ d →
    Family (ranked (m+4)) d b u ∨
    Together (small m full) (other m) d b u ∨
    Together (large m full) (tail m full) d b u

theorem apply_tests {n m b u : Int} {f : Bool} (h : tests n m f = true)
    (hc : Classes m b u f) (hb : b ≤ B n m f) :
    u ≤ 30*b+budget n m f := by
  obtain ⟨h,h₃⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,h₁⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hd,hq,hr,_⟩ := of_decide_eq_true h
  rcases hc _ hd with hm|hm|hm
  · exact ordinary h₁ hm hb
  · exact estimate h₁ h₂ hq hm hb
  exact estimate h₁ h₃ hr hm hb

def Cover (n m d g : Int) : Prop :=
  ∃ W b v L u : Int, Ledger n m W g b v L u ∧
    d ≤ m+U n m-E n/2+W ∧ d ≤ m+m*(n-m)+E n ∧
    (m ≤ 170 → Short n → ∃ f : Bool, (f=true → m=128 ∧ L ≤ 12096) ∧ Classes m b u f)

theorem bounds {n m d g : Int} (hl : 204 ≤ n) (hu : n ≤ 206) (lo : 128 ≤ m)
    (h : Cover n m d g) :
    153 ≤ m ∧ d ≤ upper n m ∧ g ≤ omitted n m := by
  obtain ⟨W,b,v,L,u,h,hd,hi,hc⟩ := h
  obtain ⟨R,O,D,j,Y,hg,hr,hE,hO,hD,hW,hL,_⟩ := id h
  by_cases top : m ≤ 170
  · obtain ⟨f,hf,hs⟩ := hc top (short hl hu)
    have ht := checked hl hu lo top (fun h => (hf h).1)
    have hw : W < target n m f := by
      apply Classical.byContradiction
      intro hge
      obtain ⟨_,hv,h₁,h₂⟩ := payment h (Int.le_of_not_gt hge)
      have hb : b ≤ B n m f := by unfold B; omega
      have hi := apply_tests ht hs hb
      unfold budget at hi
      dsimp only at hi
      omega
    have hm : 153 ≤ m := by
      unfold target at hw
      split at hw
      · cases f
        · simp only [Bool.false_eq_true,ite_false] at hw
          omega
        have hp := (hf rfl).2
        have ht' := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp ht).1).1).1
        have ha := (of_decide_eq_true ht').2.2.2 rfl
        simp only [ite_true] at hw
        omega
      omega
    unfold target at hw
    rw [ite_eq_right (by omega)] at hw
    unfold omitted
    rw [ite_eq_left top]
    omega
  unfold upper omitted
  rw [ite_eq_right top,ite_eq_right top]
  omega

end OrchardWindow
#print axioms OrchardWindow.short
#print axioms OrchardWindow.payment
#print axioms OrchardWindow.checked
#print axioms OrchardWindow.bounds
