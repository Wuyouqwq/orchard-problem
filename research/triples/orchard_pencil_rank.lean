import triples.orchard_pencil_graph

/- A displacement of cost j has two positive rank jumps with sum
   j. A linear cap per split gives a cubic bound for the total saved
   cost, both for arbitrary smooth sets and for one closed grid. -/
namespace OrchardPencil
open OrchardLosses
open OrchardIncidence (sum_sub sum_scale sum_nn)
set_option maxHeartbeats 4000000

def atCost (L : List Int) (j : Int) := total L (fun i => if i=j then 1 else 0)
def below (L : List Int) (j : Int) := total L (fun i => if i≤j then 1 else 0)
def saving (L : List Int) (j : Int) := total L (fun i => max 0 (j-i))

structure Bins (L : List Int) (r t : Int) : Prop where
  lower : ∀ i ∈ L, 2 ≤ i
  bin : ∀ i : Int, 2 ≤ i → i < t → atCost L i ≤ r*(i-1)

variable {L : List Int} {r t : Int}

theorem small (hb : Bins L r t) (n : Nat) (hn : (n:Int) < t) :
    2*below L n ≤ r*n*(n-1) := by
  induction n with
  | zero =>
    have h : below L 0 = total L (fun _ => 0) := by
      apply total_eq
      intro i hi
      have := hb.lower i hi
      simp; omega
    simp [h, total_const]
  | succ n ih =>
    have h : below L (n+1) = below L n + atCost L (n+1) := by
      unfold below atCost
      rw [← total_add]
      apply total_eq
      intro i _
      split <;> split <;> split <;> omega
    have hp : atCost L (n+1) ≤ r*n := by
      by_cases zero : n=0
      · subst n
        have hh : atCost L 1 = total L (fun _ => 0) := by
          apply total_eq
          intro i hi
          have := hb.lower i hi
          split <;> omega
        simp [hh, total_const]
      have hx := hb.bin (n+1) (by omega) (by omega)
      simpa using hx
    specialize ih (by omega)
    simp only [Int.natCast_add, Int.natCast_one, h]
    grind

theorem saved (hb : Bins L r t) (n : Nat) (hn : (n:Int) ≤ t) :
    6*saving L n ≤ r*n*(n-1)*(n-2) := by
  induction n with
  | zero =>
    have h : saving L 0 = total L (fun _ => 0) := by
      apply total_eq
      intro i hi
      have := hb.lower i hi
      omega
    simp [h, total_const]
  | succ n ih =>
    have h : saving L (n+1) = saving L n + below L n := by
      unfold saving below
      rw [← total_add]
      apply total_eq
      intro i _
      split <;> omega
    have hp := small hb n (by omega)
    specialize ih (by omega)
    simp only [Int.natCast_add, Int.natCast_one, h]
    grind

theorem rank_sum (hb : Bins L r t) (ht : 2 ≤ t) :
    6*t*L.length ≤ 6*total L id + r*t*(t-1)*(t-2) := by
  have hp := saved hb t.toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ t)] at hp
  have h : total L (fun _ => t) ≤ total L id + saving L t := by
    unfold saving
    rw [← total_add]
    apply total_le
    intro i _
    simp only [id_eq]
    omega
  rw [total_const, Int.mul_comm _ t] at h
  rw [Int.mul_assoc 6 t]
  omega

/-- For k outside points, m² translated copies per point. Each
    list of marks is cut into at most 24 arcs. A gap of cost i has
    i-1 splits and the two orientations are counted together. -/
structure Spacing (m k t W : Int) : Prop where
  data : ∃ L : List Int, W ≤ (L.length:Int)+24*k*m*m ∧
    total L id ≤ 4*k*m*m*m ∧ Bins L (12*k*m*m) t

def price (m t : Int) := 24*t+4*m+2*t*(t-1)*(t-2)

theorem upper {m k W : Int} (hs : Spacing m k t W) (ht : 2 ≤ t) :
    t*W ≤ k*m*m*price m t := by
  obtain ⟨L,h,hv,hb⟩ := hs.data
  have hp := rank_sum hb ht
  have ha := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ t by omega)
  unfold price
  grind

/-- On a closed grid of size h there are at most three arcs per
    exterior point. Each gap of cost i has length 2i. -/
structure Grid (h k t T : Int) : Prop where
  data : ∃ L : List Int, T ≤ (L.length:Int)+3*k ∧
    2*total L id ≤ k*h ∧ Bins L (3*k) t

theorem grid {h k T : Int} (hs : Grid h k t T) (ht : 2 ≤ t) :
    2*t*T ≤ k*(h+6*t+t*(t-1)*(t-2)) := by
  obtain ⟨L,h₁,hv,hb⟩ := hs.data
  have hp := rank_sum hb ht
  have ha := Int.mul_le_mul_of_nonneg_left h₁ (show 0 ≤ t by omega)
  grind

end OrchardPencil
#print axioms OrchardPencil.rank_sum
#print axioms OrchardPencil.upper
#print axioms OrchardPencil.grid
