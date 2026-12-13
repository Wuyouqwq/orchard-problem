import triples.orchard_contact_rows

namespace OrchardCompare
open OrchardMesh (Z)
open OrchardJoint (P Secondary base)
open OrchardNear (numbers belongs)
open OrchardTrade (H)
open OrchardWindow (Short short)
open OrchardClass (Classes fits estimate)
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

def Side (n : Int) (r : Row) (x p : Int) :=
  (∃ T : Int, 0 ≤ T ∧ T ≤ Z n r.m ∧ 9*T ≤ p ∧ Secondary (n-r.m) x T) ∨
  ∃ j w u e : Int, Data n r j w u e p ∧ x ≤ w-18*j+e ∧
    (Short n → ∃ W : Int, w ≤ W ∧ Model r j W u)

def Joint (n m : Int) :=
  ∃ t : Int, 0 ≤ t ∧ t ≤ 4-m%2 ∧
    ∀ r ∈ rows, r.m=m → r.kind=t →
      ∃ x y p q : Int, Side n r x p ∧ Side n r y q ∧
        2*H n ≤ x+y ∧ p+q ≤ 2*P n m

theorem side {n x p : Int} {r : Row} (hl : 204 ≤ n) (hu : n ≤ 206)
    (lo : 120 ≤ r.m) (hi : r.m ≤ 127) (hr : r ∈ rows) (h : Side n r x p) :
    score n r x p < 0 := by
  have ho := List.all_eq_true.mp checked r hr
  obtain ⟨ho,ht⟩ := Bool.and_eq_true_iff.mp ho
  obtain ⟨ho,hv⟩ := Bool.and_eq_true_iff.mp ho
  obtain ⟨ho,hb⟩ := Bool.and_eq_true_iff.mp ho
  obtain ⟨ho,ha⟩ := Bool.and_eq_true_iff.mp ho
  have hx := List.all_eq_true.mp ho n (belongs hl hu)
  obtain ⟨hz,hd⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true hd
  rcases h with ⟨T,hT,hk,hp,he⟩|⟨j,w,u,e,h,g,hs⟩
  · exact inactive (by omega) (by omega) hz hT hk hp he
  obtain ⟨W,hw,hm⟩ := hs (short hl hu)
  obtain ⟨_,_,_,hj,_⟩ := id h
  have hs : ∃ z : Phase, valid r.l z = true ∧ net r z j W u < budget n r z := by
    by_cases low : j ≤ r.first.hi
    · exact ⟨r.first,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1,
        Int.lt_of_lt_of_le (interval ha hj low hm) h₁⟩
    by_cases mid : j ≤ r.second.hi
    · exact ⟨r.second,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hb).1).1,
        Int.lt_of_lt_of_le (interval hb (by omega) mid hm) h₂⟩
    have hc : 0 ≤ cost r (late r) := by
      have hx := of_decide_eq_true hv
      unfold cost den
      unfold late den at *
      simp only at *
      omega
    have a := Int.mul_le_mul_of_nonneg_left (show r.second.hi+1 ≤ j by omega) hc
    have b : credit (late r) W u = 0 := by unfold credit late; dsimp only; grind
    have := of_decide_eq_true ht
    exact ⟨late r,hv,by unfold net; omega⟩
  obtain ⟨z,ht,hb⟩ := hs
  have hz := (of_decide_eq_true ht).2.2.1
  have hv := Int.mul_nonneg (show 0 ≤ den-z.a by omega) (show 0 ≤ W-w by omega)
  have he : net r z j W u-net r z j w u = 21*((den-z.a)*(W-w)) := by
    unfold net credit; grind
  have hx := weighted (by omega) (by omega) h ht (show net r z j w u < budget n r z by omega)
  unfold score den at hx ⊢
  omega

theorem exclude {n m : Int} (hl : 204 ≤ n) (hu : n ≤ 206) (lo : 120 ≤ m)
    (hi : m ≤ 127) : ¬ Joint n m := by
  rintro ⟨t,ht,hk,h⟩
  obtain ⟨r,hr,rfl,hy⟩ := choose lo hi ht hk
  obtain ⟨x,y,p,q,hx,hy,ha,hb⟩ := h r hr rfl hy
  have a := side hl hu lo hi hr hx
  have b := side hl hu lo hi hr hy
  have c := List.all_eq_true.mp checked r hr
  have d := (of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp c).1).2).1
  have g := Int.mul_nonneg d (show 0 ≤ 2*P n r.m-p-q by omega)
  have e : score n r x p+score n r y q =
      den*(x+y-2*H n)+r.l*(2*P n r.m-p-q) := by unfold score; grind
  unfold den at e
  omega

/- The shorter principal class calculation before the two-statistic
   estimate starts. -/
def D (n m : Int) := (21*H n-10*Z n m-base (n-m)-1)/11
def J (n m : Int) := (Z n m-D n m-1)/42

def First (n m : Int) :=
  ∃ i j u v w z e f T S : Int,
    (Short n → Classes 38 915 40 3170 i u ∧ Classes 38 915 40 3170 j v) ∧
    w ≤ u ∧ z ≤ v ∧ w+4*i+T ≤ Z n m ∧ z+4*j+S ≤ Z n m ∧ 0 ≤ T ∧ 0 ≤ S ∧
    Secondary (n-m) e T ∧ Secondary (n-m) f S ∧ 2*H n ≤ w+z-18*(i+j)+e+f

theorem start_checked : (numbers 204 206).all (fun n =>
    (numbers 109 119).all (fun m => fits 38 915 40 3170 (J n m) (D n m))) = true := by
  decide +kernel

theorem first {n m : Int} (hl : 204 ≤ n) (hu : n ≤ 206) (lo : 109 ≤ m)
    (hi : m ≤ 119) : ¬ First n m := by
  rintro ⟨i,j,u,v,w,z,e,f,T,S,hs,hw,hz,hi',hj',ht,hs',he,hf,hh⟩
  have ht' := List.all_eq_true.mp (List.all_eq_true.mp start_checked n (belongs hl hu))
    m (belongs lo hi)
  obtain ⟨h₁,h₂⟩ := hs (short hl hu)
  have cost' : ∀ b a c : Int, Classes 38 915 40 3170 b c → a ≤ c → a+4*b ≤ Z n m →
      a ≤ 38*b+D n m := by
    intro b a c hc ha hb
    by_cases hl : b ≤ J n m
    · have := estimate ht' hl hc
      omega
    unfold J at hl
    omega
  have a := cost' i w u h₁ hw (by omega)
  have b := cost' j z v h₂ hz (by omega)
  have c := secondary (by omega) (by omega) he
  have d := secondary (by omega) (by omega) hf
  unfold D at a b
  omega

end OrchardCompare
#print axioms OrchardCompare.side
#print axioms OrchardCompare.exclude
#print axioms OrchardCompare.first
