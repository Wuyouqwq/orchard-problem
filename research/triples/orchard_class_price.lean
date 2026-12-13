import triples.orchard_joint

/- Two simultaneous slopes on a distinguished class and a quadratic
   estimate on the rest. The input records one chosen class, possibly
   empty, and all of the other classes. Only the chosen class may
   violate the extra bound on the smaller complete pairs. -/

namespace OrchardClass
open OrchardJoint (Partial cap tail)
open OrchardNear (numbers belongs)
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000

def Main (p r I i u : Int) : Prop :=
  0 ≤ i ∧ 3*u ≤ 2*i*i ∧ 15*u ≤ r*i ∧ u ≤ p*i+I

inductive Others (p r c I : Int) : Int → Int → Prop where
  | empty : Others p r c I 0 0
  | add {i u b w} : Main p r I i u → (u ≤ c*i ∨ 2*u ≤ i*i+3) →
      Others p r c I b w → Others p r c I (i+b) (u+w)

def Classes (p r c I b M : Int) : Prop :=
  ∃ i u j w : Int, b = i+j ∧ M = u+w ∧ Main p r I i u ∧ Others p r c I j w

def low (p : Int) := 3*p/2+1

theorem minimum {p r I i u : Int} (hi : Main p r I i u) (hu : p*i < u) : low p ≤ i := by
  obtain ⟨hn,hq,_⟩ := hi
  have : 3*p < 2*i := by
    apply Classical.byContradiction
    intro h
    have ht := Int.mul_le_mul_of_nonneg_right (Int.le_of_not_gt h) hn
    rw [Int.mul_assoc 3] at ht
    omega
  unfold low
  omega

theorem append {r c i u j w : Int} (hi : 37 ≤ i) (hj : 37 ≤ j)
    (h₁ : Partial r c i u) (h₂ : Partial r c j w) :
    Partial r c (i+j) (u+w) := by
  obtain ⟨a,b,d⟩ := h₁
  obtain ⟨e,f,g⟩ := h₂
  refine ⟨OrchardDensity.squares (by omega) (by omega) a e,
    by rw [Int.mul_add r]; omega,?_⟩
  rw [Int.mul_add c,Int.mul_add (i+j),Int.add_mul,Int.add_mul,Int.mul_comm j i]
  have h := Int.mul_le_mul_of_nonneg_right hi (show 0 ≤ j by omega)
  have ii := Int.mul_le_mul_of_nonneg_right hi (show 0 ≤ i by omega)
  have jj := Int.mul_le_mul_of_nonneg_right hj (show 0 ≤ j by omega)
  rcases d with d|d <;> rcases g with g|g
  · omega
  · by_cases hjc : c ≤ j
    · have := Int.mul_le_mul_of_nonneg_left hjc (show 0 ≤ i by omega)
      rw [Int.mul_comm i c] at this
      omega
    have := Int.mul_le_mul_of_nonneg_right (show j ≤ c by omega) (show 0 ≤ j by omega)
    omega
  · by_cases hic : c ≤ i
    · have := Int.mul_le_mul_of_nonneg_right hic (show 0 ≤ j by omega)
      omega
    have := Int.mul_le_mul_of_nonneg_right (show i ≤ c by omega) (show 0 ≤ i by omega)
    omega
  · omega

/-- Discard classes with no positive excess at the new price. -/
theorem collect {p r c I b w : Int} (hp : 24 ≤ p) (h : Others p r c I b w) :
    ∃ t v : Int, t ≤ b ∧ w-p*b ≤ v-p*t ∧
      ((t = 0 ∧ v = 0) ∨ (low p ≤ t ∧ Partial r c t v)) := by
  induction h with
  | empty => exact ⟨0,0,by omega,by omega,Or.inl ⟨rfl,rfl⟩⟩
  | @add i u j z hi hx _ ih =>
    obtain ⟨t,v,ht,hv,ha⟩ := ih
    have hn := hi.1
    rw [Int.mul_add p]
    by_cases hu : u ≤ p*i
    · exact ⟨t,v,by omega,by omega,ha⟩
    have hl := minimum hi (Int.lt_of_not_ge hu)
    have hr : Partial r c i u := ⟨hi.2.1,hi.2.2.1,hx⟩
    rcases ha with ⟨rfl,rfl⟩|⟨hg,hs⟩
    · exact ⟨i,u,by omega,by rw [Int.mul_zero] at hv; omega,Or.inr ⟨hl,hr⟩⟩
    refine ⟨i+t,u+v,by omega,by rw [Int.mul_add]; omega,Or.inr ⟨?_,?_⟩⟩
    · unfold low at *
      omega
    exact append (by unfold low at *; omega) (by unfold low at *; omega) hr hs

def fits (p r c I J D : Int) : Bool :=
  decide (24 ≤ p ∧ p ≤ c ∧ 15*p ≤ r ∧ 0 ≤ I ∧ I ≤ D) &&
   (numbers (low p) (J-low p)).all (fun i =>
      decide (cap r i + tail r c (J-i) - p*J ≤ D))

theorem extend {p r c i w t : Int} (hp : 24 ≤ p) (hr : 15*p ≤ r)
    (hc : p ≤ c) (hi : low p ≤ i) (ht : i ≤ t)
    (h : Partial r c i w) : w-p*i ≤ tail r c t-p*t := by
  obtain ⟨hq,hl,hq'⟩ := h
  unfold low at hi
  have pos : 0 ≤ t-i := by omega
  have a := Int.mul_le_mul_of_nonneg_right hr pos
  have b := Int.mul_le_mul_of_nonneg_right hc pos
  rw [Int.mul_assoc,Int.mul_sub,Int.mul_sub r] at a
  rw [Int.mul_sub,Int.mul_sub] at b
  have hp' := Int.mul_le_mul_of_nonneg_left ht (show 0 ≤ p by omega)
  have d := Int.mul_nonneg pos (show 0 ≤ t+i-2*p by omega)
  have eq : (t-i)*(t+i-2*p) = t*t-i*i-2*(p*t-p*i) := by grind
  unfold tail cap
  rw [Int.mul_assoc 2] at hq
  rw [Int.mul_assoc 2]
  rcases hq' with hq'|hq' <;> omega

theorem positive {p r c I J D i u j w : Int} (h : fits p r c I J D = true)
    (hj : i+j ≤ J) (hi : Main p r I i u) (hu : p*i < u)
    (hs : Others p r c I j w) : u+w-p*(i+j) ≤ D := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,hc,hr,_,hd⟩ := of_decide_eq_true h₁
  have hmin := minimum hi hu
  obtain ⟨t,v,ht,hv,empty|⟨hg,hv'⟩⟩ := collect hp hs
  · obtain ⟨rfl,rfl⟩ := empty
    rw [Int.mul_zero] at hv
    rw [Int.mul_add]
    have := hi.2.2.2
    omega
  have htest := of_decide_eq_true
    (List.all_eq_true.mp h₂ i (belongs hmin (by omega)))
  have hcap : u ≤ cap r i := by
    obtain ⟨_,hu',hr',_⟩ := hi
    unfold cap
    omega
  have he := extend hp hr hc hg (show t ≤ J-i by omega) hv'
  rw [Int.mul_sub] at he
  rw [Int.mul_add]
  omega

theorem estimate {p r c I J D b M : Int} (h : fits p r c I J D = true)
    (hb : b ≤ J) (hm : Classes p r c I b M) : M ≤ p*b+D := by
  have hx : ∀ j w, Others p r c I j w → j ≤ J → w ≤ p*j+D := by
    intro j w hs
    induction hs with
    | empty =>
      have := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
      rw [Int.mul_zero]
      omega
    | @add i u j w hi _ hs ih =>
      intro hj
      by_cases hu : p*i < u
      · have := positive h hj hi hu hs
        omega
      have := ih (by have := hi.1; omega)
      rw [Int.mul_add]
      omega
  obtain ⟨i,u,j,w,rfl,rfl,hi,hs⟩ := hm
  by_cases hu : p*i < u
  · have := positive h hb hi hu hs
    omega
  have := hx j w hs (by have := hi.1; omega)
  rw [Int.mul_add]
  omega

end OrchardClass
#print axioms OrchardClass.minimum
#print axioms OrchardClass.append
#print axioms OrchardClass.collect
#print axioms OrchardClass.extend
#print axioms OrchardClass.positive
#print axioms OrchardClass.estimate
