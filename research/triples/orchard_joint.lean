import triples.orchard_ranked

/- The same original paths pay for mixed triples on the smaller
   curves and bound the number of chains on the largest one.
   The group and projection arguments supplying the class bounds
   are in joint.md.  All charges below are integral. -/
namespace OrchardJoint
open OrchardChains (ints)
open OrchardMesh (Z delta profiles)
open OrchardScale (J2 U)
open OrchardCredit (H18)
open OrchardRanked (Short short)
open OrchardNear (belongs)
set_option maxHeartbeats 180000000
set_option maxRecDepth 32000

/-- i and o count distinct pivots, not paths. Use both bounds on
    twice the number of mixed triples. Each unused pure triple
    pays for at most four ends at 3/2 each. -/
theorem pivot_charge (s i o j k t b z Y w e : Int)
    (hi' : 0 ≤ i) (hi : i ≤ 9) (ho : 0 ≤ o) (hs : 33 ≤ s) (hc : o ≤ s)
    (hj : i ≤ j) (hk : o ≤ k) (hb : 0 ≤ b)
    (h₁ : 2*t ≤ i*o) (h₂ : 2*t ≤ 7*k+z+b)
    (h₃ : w+6*b ≤ 6*t+Y) (he : e ≤ w-18*(j+k)) :
    2*e ≤ 2*Y+3*z+12*s-324 := by
  have h : 3*(i*o)-15*o-36*i ≤ 12*s-324 := by
    by_cases low : i ≤ 5
    · have := Int.mul_le_mul_of_nonneg_right low ho
      omega
    have h₄ := Int.mul_nonneg (show 0 ≤ 9-i by omega) (show 0 ≤ s-12 by omega)
    have h₅ := Int.mul_nonneg (show 0 ≤ i-5 by omega) (show 0 ≤ s-o by omega)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at h₄
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at h₅
    omega
  omega

theorem profile_checked : profiles.all (fun r =>
    decide (51 < r.a) || r.hull.all (fun z =>
      decide (z.2-18*z.1 ≤ 40*(r.a-9)-1296))) = true := by decide +kernel

/-- Sum of exterior populations of t smaller curves. For multiplicity
    d use (d-l)(d-l-1) ≥ 0, for l between 1 and 4. -/
def maxSum (k t : Int) :=
  let a := 9*t*(t-1)
  min (42*t) (min ((2*k+a)/2) (min ((6*k+a)/4) (min ((12*k+a)/6) ((20*k+a)/8))))

def base (k : Int) := max 10248 (500*k-34000)
def secondaryOK (k t : Int) := decide (500*maxSum k t-15876*t ≤ base k)

theorem capacity_checked : (ints 85 104).all (fun k =>
    (ints 0 16).all (secondaryOK k)) = true := by decide +kernel

def Secondary (k e T : Int) : Prop :=
  ∃ t S : Int, 0 ≤ t ∧ (1089-9*k)*t ≤ 24*k ∧ S ≤ maxSum k t ∧
    e ≤ 40*S-1296*t ∧ e ≤ T+6*S-162*t

theorem secondary {k e T : Int} (hl : 85 ≤ k) (hu : k ≤ 104) (h : Secondary k e T) :
    21*e ≤ 10*T+base k := by
  obtain ⟨t,S,ht,hb,hs,he,he'⟩ := h
  have mul := Int.mul_le_mul_of_nonneg_right (show 153 ≤ 1089-9*k by omega) ht
  have hc := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp capacity_checked k (belongs hl hu)) t (belongs ht (by omega)))
  omega

def units (a : Int) := OrchardAugment.ranked (max 130 a)
def price (a : Int) : Int := if a ≤ 134 then 38 else 32
def allowance (a : Int) : Int :=
  if a < 130 then 4450 else
  [4470,4580,4730,4840,5000,6120,6350,6410,6640,6700,6940][(a-130).toNat]?.getD 0

def P (n a : Int) := 4*J2 n+n-delta n-4-8*a*(n-a)-9*U n a

/-- Upper bound from the two systems. Every pure recognition on a
    different cubic costs 9/8 at each of its directed positions. -/
theorem path_bill (n a j b S g v J Y O : Int)
    (hj : j ≤ b) (hS : 2*U n a+O+g ≤ S) (hg : 0 ≤ g)
    (hv : g+2*v ≤ 4*(n-delta n-4)) (hJ : J ≤ J2 n)
    (hpay : 16*a*(n-a)+9*S+72*b+9*Y ≤ 8*J+g+v) :
    72*j+9*(Y+O) ≤ 2*P n a := by
  unfold P
  rw [Int.mul_assoc 16] at hpay
  rw [Int.mul_assoc 8]
  omega

def budget (n a : Int) :=
  if a ≤ 125 ∨ (213 ≤ n ∧ a ≤ 126) ∨ (219 ≤ n ∧ a ≤ 129) ∨ (222 ≤ n ∧ a ≤ 132) then (21*H18 n-10*Z n a-base (n-a)-1)/11
  else if a ≤ 134 then (1071*H18 n-198*Z n a-182*P n a-1)/873
  else (36*H18 n-7*P n a-1)/36

def cutoff (n a : Int) := (Z n a-budget n a-1)/(price a+4)

/-- Discard every class with u ≤ p*i at p = 38 or 32. -/
theorem minimum {a i u : Int} (hi : 0 ≤ i) (h : 3*u ≤ 2*i*i) (hu : price a*i < u) :
    49 ≤ i := by
  have hp := Int.mul_le_mul_of_nonneg_right (show 32 ≤ price a by unfold price; split <;> omega) hi
  by_cases low : i ≤ 48
  · have := Int.mul_le_mul_of_nonneg_right low hi
    rw [Int.mul_assoc 2 i i] at h
    omega
  omega

def Partial (r c j w : Int) : Prop :=
  3*w ≤ 2*j*j ∧ 15*w ≤ r*j ∧ (w ≤ c*j ∨ 2*w ≤ j*j+3)

inductive Rest (r c : Int) : Int → Int → Prop where
  | empty : Rest r c 0 0
  | add {i u j w} : 49 ≤ i → Partial r c i u → Rest r c j w → Rest r c (i+j) (u+w)

theorem combine {r c j w : Int} (hc : c = 38 ∨ c = 44) (h : Rest r c j w) :
    (j = 0 ∧ w = 0 ∨ 49 ≤ j) ∧ Partial r c j w := by
  induction h with
  | empty => simp [Partial]
  | @add i u j w hi hu _ ih =>
    obtain ⟨hj,hq,hr,hw⟩ := ih
    obtain ⟨h₁,h₂,h₃⟩ := hu
    have hj' : 0 ≤ j := by omega
    refine ⟨Or.inr (by omega),OrchardDensity.squares (by omega) hj' h₁ hq,
      by rw [Int.mul_add r]; omega,?_⟩
    rw [Int.mul_add c,Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_add,Int.mul_comm j i]
    rcases hj with ⟨rfl,rfl⟩|hj
    · simpa using h₃
    have b₁ := Int.mul_le_mul_of_nonneg_left hj (show 0 ≤ i by omega)
    have b₂ := Int.mul_le_mul_of_nonneg_right hi hj'
    have bi := Int.mul_nonneg (show 0 ≤ i by omega) (show 0 ≤ i by omega)
    have bj := Int.mul_nonneg hj' hj'
    rcases hc with rfl|rfl <;> rcases h₃ with h₃|h₃ <;> rcases hw with hw|hw <;> omega

def cap (r j : Int) := min (2*j*j/3) (r*j/15)
def tail (r c j : Int) := min (cap r j) (max (c*j) ((j*j+3)/2))

def Book (a j M : Int) : Prop :=
  M ≤ 58*j ∨
    ∃ i u t w : Int, 49 ≤ i ∧ 3*u ≤ 2*i*i ∧ 15*u ≤ units a*i ∧
      u ≤ price a*i+allowance a ∧ i+t ≤ j ∧ M-price a*j ≤ u+w-price a*(i+t) ∧
      (((u ≤ 44*i ∨ 2*u ≤ i*i+3) ∧ Rest (units a) 44 t w) ∨ Rest 735 38 t w)

def splits (a J D i : Int) :=
  let r := units a
  let t := J-i
  decide (tail r 44 i+tail r 44 t-price a*J ≤ D ∧
    cap r i+tail 735 38 t-price a*J ≤ D)

def fits (n a : Int) :=
  let D := budget n a
  let J := cutoff n a
  decide (0 ≤ allowance a ∧ allowance a ≤ D ∧ 570 ≤ units a ∧ 0 ≤ J ∧
    (58-price a)*J ≤ D ∧ Z n a-(price a+4)*(J+1) ≤ D) &&
  (ints 49 (J-49)).all (splits a J D)

theorem checked : (ints 210 224).all (fun n =>
    (ints 120 (OrchardScale.largest n)).all (fits n)) = true := by decide +kernel

theorem extend {r c p t w l : Int} (ha : 570 ≤ r) (hc : c = 38 ∨ c = 44)
    (hp : p = 32 ∨ p = 38) (ht : 49 ≤ t) (hl : t ≤ l) (h : Partial r c t w) :
    w-p*t ≤ tail r c l-p*l := by
  obtain ⟨hq,hr,ho⟩ := h
  have mul := Int.mul_le_mul_of_nonneg_right ha (show 0 ≤ l-t by omega)
  rw [Int.mul_sub,Int.mul_sub] at mul
  have diff := Int.mul_nonneg (show 0 ≤ l-t by omega) (show 0 ≤ l+t-76 by omega)
  have eq : (l-t)*(l+t-76) = l*l-t*t-76*(l-t) := by grind
  rw [show 2*t*t = 2*(t*t) by grind] at hq
  unfold tail cap
  rw [show 2*l*l = 2*(l*l) by grind]
  rcases hp with rfl|rfl <;> rcases hc with rfl|rfl <;> omega

theorem side {n a j M w : Int} (ht : fits n a = true) (h : Book a j M)
    (hw : w ≤ M) (hj : w+4*j ≤ Z n a) : w-price a*j ≤ budget n a := by
  let J := cutoff n a
  let p := price a
  have hp : price a = 32 ∨ price a = 38 := by unfold price; split <;> omega
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨_,hb,hr,_,hsmall,he⟩ := of_decide_eq_true h₁
  rw [Int.mul_add,Int.add_mul] at he
  rw [Int.sub_mul] at hsmall
  by_cases late : cutoff n a < j
  · rcases hp with q|q <;> rw [q] at he ⊢ <;> omega
  rcases h with h|⟨i,u,t,v,hi,hq,hl,hu,hs,hgain,alt⟩
  · rcases hp with q|q <;> rw [q] at hsmall ⊢ <;> omega
  have claim (c r : Int) (hc : c = 38 ∨ c = 44) (hr' : 570 ≤ r)
      (hrest : Rest r c t v)
      (start : 49 ≤ t → u+tail r c (J-i)-p*J ≤ budget n a) :
      w-price a*j ≤ budget n a := by
    obtain ⟨h₀,hv⟩ := combine hc hrest
    rcases h₀ with ⟨rfl,rfl⟩|hh
    · simp only [Int.add_zero] at hgain
      omega
    have next := extend (l := cutoff n a-i) hr' hc hp hh (by omega) hv
    have hstart := start hh
    unfold J p at hstart
    rw [Int.mul_add] at hgain
    rw [Int.mul_sub] at next
    omega
  rcases alt with ⟨h₀,hrest⟩|hrest
  · apply claim 44 (units a) (Or.inr rfl) hr hrest
    intro hh
    have check := (of_decide_eq_true
      (List.all_eq_true.mp h₂ i (belongs hi (by omega)))).1
    have : u ≤ tail (units a) 44 i := by unfold tail cap; omega
    unfold J p
    omega
  · apply claim 38 735 (Or.inl rfl) (by decide) hrest
    intro hh
    have check := (of_decide_eq_true
      (List.all_eq_true.mp h₂ i (belongs hi (by omega)))).2
    have : u ≤ cap (units a) i := by unfold cap; omega
    unfold J p
    omega

/-- T sums the pure exterior directions and the pure recognitions
    on other curves across both systems. -/
def Direct (n a : Int) : Prop :=
  ∃ j k M N w z T e : Int, (Short n → Book a j M ∧ Book a k N) ∧
    w ≤ M ∧ z ≤ N ∧ w+4*j ≤ Z n a ∧ z+4*k ≤ Z n a ∧
    w+4*j+z+4*k+T ≤ 2*Z n a ∧ 0 ≤ T ∧
    (if a ≤ 125 ∨ (213 ≤ n ∧ a ≤ 126) ∨ (219 ≤ n ∧ a ≤ 129) ∨ (222 ≤ n ∧ a ≤ 132) then ∃ e₁ e₂ t₁ t₂ : Int, e = e₁+e₂ ∧ T = t₁+t₂ ∧
      Secondary (n-a) e₁ t₁ ∧ Secondary (n-a) e₂ t₂
    else 7*e ≤ 12*T ∧ 72*(j+k)+9*T ≤ 2*P n a) ∧
    2*H18 n ≤ w+z-18*(j+k)+e

theorem exclusion (n a : Int) (hl : 210 ≤ n) (hu : n ≤ 224)
    (hb : 120 ≤ a) (ha : a ≤ OrchardScale.largest n) : ¬ Direct n a := by
  rintro ⟨j,k,M,N,w,z,T,e,hc,hw,hz,hj,hk,hZ,hT,hpay,hH⟩
  obtain ⟨h₁,h₂⟩ := hc (short n hl (by omega))
  have ht := List.all_eq_true.mp (List.all_eq_true.mp checked n (belongs hl hu)) a (belongs hb ha)
  have hs := side ht h₁ hw hj
  have hs' := side ht h₂ hz hk
  unfold price budget at hs hs'
  split at hpay
  · obtain ⟨e₁,e₂,t₁,t₂,rfl,rfl,h₃,h₄⟩ := hpay
    have hh := secondary (by omega) (by omega) h₃
    have hi := secondary (by omega) (by omega) h₄
    rw [ite_eq_left (by omega),ite_eq_left (by omega)] at hs hs'
    omega
  · obtain ⟨he,hb'⟩ := hpay
    by_cases small : a ≤ 134
    · rw [ite_eq_left small,ite_eq_right (by omega),ite_eq_left small] at hs hs'
      omega
    · rw [ite_eq_right small,ite_eq_right (by omega),ite_eq_right small] at hs hs'
      omega

end OrchardJoint
#print axioms OrchardJoint.pivot_charge
#print axioms OrchardJoint.profile_checked
#print axioms OrchardJoint.capacity_checked
#print axioms OrchardJoint.path_bill
#print axioms OrchardJoint.checked
#print axioms OrchardJoint.combine
#print axioms OrchardJoint.side
#print axioms OrchardJoint.exclusion
