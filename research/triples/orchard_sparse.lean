import triples.orchard_near

/- A translation with 64..71 surviving points rules out a large
   full orbit. Count the remaining triples by an integer sum. -/
namespace OrchardSparse
open OrchardNear (bonus E)
set_option maxHeartbeats 10000000

def cap4 (m : Int) := 3*(m-8)*(m-8)+12

/-- A block pays all six directions. The first alternative is the
    increasing-chain bound together with the count of literal sums.
    Two complete orbits can instead use the second alternative. -/
structure Block (C j u : Int) : Prop where
  small : u = 0 ∧ 0 ≤ j ∨ 3 ≤ j
  rate : u ≤ 111*j
  model : (2*u ≤ j*j+3 ∧ 4*u ≤ C) ∨ (4*u ≤ 3*j*j ∧ u ≤ 102*j)

theorem one {C j u : Int} (h : Block C j u) :
    0 ≤ j ∧ (j ≤ 50 → u ≤ 38*j) ∧
    (u ≤ 102*j ∨ (204 ≤ j ∧ 444*u ≤ 444*38*j+73*C)) := by
  obtain ⟨hs,hr,hb⟩ := h
  have hj : 0 ≤ j := by omega
  have square : 4*u ≤ 3*j*j := by
    rcases hb with h|h
    · rcases hs with h₀|h₀
      · rw [h₀.1]
        have hh := Int.mul_nonneg (show 0 ≤ 3*j by omega) hj
        omega
      have hx := Int.mul_nonneg (show 0 ≤ j-3 by omega) (show 0 ≤ j+3 by omega)
      have he : (j-3)*(j+3) = j*j-9 := by grind
      rw [Int.mul_assoc]
      omega
    · exact h.1
  refine ⟨hj, ?_, ?_⟩
  · intro hl
    have hp := Int.mul_nonneg (show 0 ≤ 3*j by omega) (show 0 ≤ 50-j by omega)
    rw [Int.mul_sub, Int.mul_right_comm 3 j 50] at hp
    omega
  · by_cases hl : j ≤ 203
    · rcases hb with h₀|h₀
      · rcases hs with h|h
        · omega
        have hp := Int.mul_nonneg (show 0 ≤ j-1 by omega) (show 0 ≤ 203-j by omega)
        have he : (j-1)*(203-j) = 204*j-203-j*j := by grind
        omega
      · omega
    · omega

inductive Blocks (C : Int) : Int → Int → Prop where
  | empty : Blocks C 0 0
  | add {j u b M} : Block C j u → Blocks C b M → Blocks C (j+b) (u+M)

theorem combine {C b M : Int} (h : Blocks C b M) :
    0 ≤ b ∧ (b ≤ 50 → M ≤ 38*b) ∧
    (b ≤ 254 → M ≤ 102*b ∨ (204 ≤ b ∧ 444*M ≤ 444*38*b+73*C)) := by
  induction h with
  | empty => omega
  | add h _ ih =>
    have := one h
    omega

/-- Raw counts at the same price-nine system. x is the translation loss
    and v counts unassigned pure internal directions. -/
def Account (n k x : Int) : Prop :=
  let m := n-k
  let U := k*(m-k+1)
  ∃ S g z J b v L M : Int, U+g ≤ S ∧ 0 ≤ g ∧ g+2*z ≤ E n ∧
    4*J ≤ 377*(n-bonus n)-2768 ∧
    40*m*k+45*S+360*b+36*v ≤ 40*J+5*(g+z) ∧
    x*(m-x) ≤ m+S ∧ (x-2*k-2)*(m-x) ≤ g ∧
    0 ≤ v ∧ m*(m-1) ≤ L+S ∧ L ≤ M+8*b+3*v ∧ Blocks (cap4 m) b M

def lower (m k x : Int) : Int :=
  max (x*(m-x)-m) (k*(m-k+1)+max 0 ((x-2*k-2)*(m-x)))

def money (n k : Int) : Int :=
  5*(2*(755*(n-bonus n)-5540)-k*(n-k-k+1))-80*((n-k)*k)

def test (n k x : Int) : Bool :=
  let m := n-k
  let T := lower m k x
  let P := money n k-85*T
  let L := m*(m-1)-T
  decide (191 ≤ m ∧ m ≤ 195 ∧ 64 ≤ m-x ∧ m-x ≤ 71 ∧
    P ≤ 254*720 ∧ 110*P < 720*L ∧
    46*444*P+720*73*cap4 m < 720*444*L)

theorem exclude (n k x : Int) (ht : test n k x = true) : ¬ Account n k x := by
  rintro ⟨S,g,z,J,b,v,L,M,hS,hg,hz,hJ,hpay,hx,hx',hv,hL,hM,h⟩
  have ha := combine h
  unfold test at ht
  dsimp only at ht
  have h₁ := of_decide_eq_true ht
  unfold money lower at h₁
  unfold E at hz
  rw [Int.mul_assoc 40 (n-k)] at hpay
  have h₂ : 720*b+72*v ≤ money n k-85*S := by
    unfold money
    omega
  have h₃ : lower (n-k) k x ≤ S := by unfold lower; omega
  unfold lower at h₃
  unfold money at h₂
  omega

end OrchardSparse
#print axioms OrchardSparse.one
#print axioms OrchardSparse.combine
#print axioms OrchardSparse.exclude
