import triples.orchard_support
import triples.orchard_contacts

/- Keep the unique complete pair separate, and combine any number of
   ordinary (three-colour) classes using their quadratic bound. -/
namespace OrchardLots
open OrchardNear (numbers belongs)
set_option maxHeartbeats 8400000

def square (pair : Bool) (i u : Int) :=
  if pair then 3*u ≤ 2*i*i else 2*u ≤ i*i+3

def cap (pair : Bool) (r i : Int) :=
  min ((r*i)/15) (if pair then 2*i*i/3 else (i*i+3)/2)

def start (pair : Bool) : Int := if pair then 46 else 60

def Item (pair : Bool) (r D i u : Int) : Prop :=
  0 ≤ i ∧ (i=0 → u=0) ∧ square pair i u ∧ 15*u ≤ r*i ∧ u ≤ 30*i+D

inductive Family (r D : Int) : Int → Int → Prop where
  | nil : Family r D 0 0
  | add {i u j v} : Item false r D i u → Family r D j v → Family r D (i+j) (u+v)

def Together (r s D j u : Int) : Prop :=
  ∃ i w k z : Int, j=i+k ∧ u=w+z ∧ Item true r D i w ∧ Family s D k z

def fits (pair : Bool) (r s B D : Int) : Bool :=
  decide (450 ≤ s ∧ 0 ≤ D) &&
    (numbers (start pair) (B-60)).all (fun i =>
      decide (cap pair r i + cap false s (B-i) ≤ 30*B+D))

variable {p : Bool} {r s B D i u j v : Int}

theorem large (hi : Item p r D i u) (hu : 30*i < u) : start p ≤ i := by
  obtain ⟨hn,hz,h,_,_⟩ := hi
  have hp : 0 < i := by
    by_cases h₁ : i=0
    · have := hz h₁
      omega
    omega
  cases p
  · change 2*u ≤ i*i+3 at h
    change 60 ≤ i
    by_cases h₂ : 60 ≤ i
    · exact h₂
    have a := Int.mul_nonneg (show 0 ≤ i-1 by omega) (show 0 ≤ 59-i by omega)
    have e : (i-1)*(59-i) = 60*i-i*i-59 := by grind
    omega
  change 3*u ≤ 2*i*i at h
  change 46 ≤ i
  by_cases h₂ : 46 ≤ i
  · exact h₂
  have a := Int.mul_le_mul_of_nonneg_right (show i ≤ 45 by omega) hn
  rw [Int.mul_assoc 2] at h
  omega

theorem bounded (hi : Item p r D i u) : u ≤ cap p r i := by
  obtain ⟨_,_,h,h₀,_⟩ := hi
  unfold square at h
  unfold cap
  cases p <;> simp only [Bool.false_eq_true, ite_true, ite_false] at * <;> omega

theorem gather (h : Family s D j v) :
    ∃ t z : Int, t ≤ j ∧ v-30*j ≤ z-30*t ∧
      ((t=0 ∧ z=0) ∨ (60 ≤ t ∧ 2*z ≤ t*t+3 ∧ 15*z ≤ s*t)) := by
  induction h with
  | nil => exact ⟨0,0,by omega,by omega,Or.inl ⟨rfl,rfl⟩⟩
  | @add a b j w h _ ih =>
    obtain ⟨t,z,ht,hz,hw⟩ := ih
    have ha := h.1
    by_cases hx : b ≤ 30*a
    · exact ⟨t,z,by omega,by omega,hw⟩
    have h₀ : 60 ≤ a := large h (by omega)
    obtain ⟨_,_,hq,hl,_⟩ := h
    change 2*b ≤ a*a+3 at hq
    rcases hw with ⟨rfl,rfl⟩|⟨h₁,h₂,h₃⟩
    · exact ⟨a,b,by omega,by omega,Or.inr ⟨h₀,hq,hl⟩⟩
    have pos := Int.mul_le_mul_of_nonneg_right h₀ (show 0 ≤ t by omega)
    have e : (a+t)*(a+t) = a*a+t*t+2*(a*t) := by grind
    refine ⟨a+t,b+z,by omega,by omega,Or.inr ⟨by omega,by omega,?_⟩⟩
    rw [Int.mul_add s]
    omega

theorem extend {t z : Int} (hs : 450 ≤ s) (ht : 60 ≤ t)
    (hq : 2*z ≤ t*t+3) (hl : 15*z ≤ s*t) (hb : t ≤ j) :
    z-30*t ≤ cap false s j - 30*j := by
  have h₁ := Int.mul_le_mul_of_nonneg_right hs (show 0 ≤ j-t by omega)
  rw [Int.mul_sub s] at h₁
  have h₂ := Int.mul_nonneg (show 0 ≤ j-t by omega) (show 0 ≤ j+t-60 by omega)
  have e : (j-t)*(j+t-60) = j*j-t*t-60*j+60*t := by grind
  change z-30*t ≤ min ((s*j)/15) ((j*j+3)/2) - 30*j
  omega

theorem combine (hc : fits p r s B D = true) (hi : Item p r D i u)
    (hu : 30*i < u) (hv : Family s D j v) (hb : i+j ≤ B) :
    u+v ≤ 30*(i+j)+D := by
  obtain ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp hc
  have hl := large hi hu
  have hi' := bounded hi
  obtain ⟨t,z,ht,hz,empty|⟨h₀,h₁,h₂⟩⟩ := gather hv
  · have := hi.2.2.2.2
    omega
  have hm := of_decide_eq_true (List.all_eq_true.mp hc i (belongs hl (by omega)))
  have he := extend (of_decide_eq_true hs).1 h₀ h₁ h₂ (show t ≤ B-i by omega)
  omega

theorem ordinary (ht : fits false s s B D = true) (hv : Family s D j v)
    (hb : j ≤ B) : v ≤ 30*j+D := by
  induction hv with
  | nil =>
    have := (of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1).2
    omega
  | @add a b j w h rest ih =>
    by_cases hx : b ≤ 30*a
    · have hn := h.1
      have := ih (by omega)
      omega
    exact combine ht h (by omega) rest hb

theorem estimate {l : Int} (ht : fits false l l B D = true)
    (hc : fits true r s B D = true) (hs : s ≤ l)
    (hv : Together r s D j v) (hb : j ≤ B) : v ≤ 30*j+D := by
  obtain ⟨i,w,k,z,rfl,rfl,hi,hz⟩ := hv
  by_cases hw : w ≤ 30*i
  · have hn := hi.1
    have h : Family l D k z := by
      clear hb
      induction hz with
      | nil => exact .nil
      | add it _ ih =>
        obtain ⟨a,b,c,d,e⟩ := it
        exact .add ⟨a,b,c,Int.le_trans d (Int.mul_le_mul_of_nonneg_right hs a),e⟩ ih
    have := ordinary ht h (by omega)
    omega
  exact combine hc hi (by omega) hz hb

end OrchardLots
#print axioms OrchardLots.ordinary
#print axioms OrchardLots.estimate
