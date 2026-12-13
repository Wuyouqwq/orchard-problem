import triples.orchard_pencil_rank

/- An arbitrary integral cubic. The two geometric inputs to the
   exclusion are the local partner counts and the spacing inequalities
   on the real normalisation. The latter involve no angle coordinates. -/
namespace OrchardPencil
open OrchardLosses
set_option maxHeartbeats 7500000

variable {α : Type} {m k t B d w : Int}

def budget (m k t : Int) :=
  k*m*m*price m t + 4*t*(m-1)*k*(m+k-4)

/-- In the cut let B count both orders of the internal pairs on
    mixed triples. H is their matrix, g is internal defect degree,
    s is the number of partners on pure internal triples. -/
structure Input (P : List α) (H : α → α → Int) (h g s : α → Int)
    (m k t B : Int) : Prop where
  graph : Graph P H h m B
  rows : Rows P h g s m k
  mixed : k*(m-k+1)-(m+k-4) ≤ B
  defects : total P g ≤ 2*(m+k-4)
  spacing : Spacing m k t (mass P H s)

variable {P : List α} {H : α → α → Int} {h g s : α → Int}

theorem necessary (hi : Input P H h g s m k t B)
    (hk : 1 ≤ k) (hm : k < m) (ht : 2 ≤ t) (hd : d=m-1-k) :
    (k-1)*d+3 ≤ B ∧
    t*d*d*B ≤ budget m k t ∧
    t*d*B*(m*(k-1)-B) ≤ m*budget m k t ∧
    3*t*(k-1)*(m-2)*d*d ≤ 8*budget m k t := by
  let W := mass P H s + 2*(m-1)*k*total P g
  have h₁ := upper hi.spacing ht
  have h₂ := Int.mul_le_mul_of_nonneg_left hi.defects
    (show 0 ≤ t*(2*(m-1)*k) from Int.mul_nonneg (by omega)
      (Int.mul_nonneg (by omega) (by omega)))
  have hw : t*W ≤ budget m k t := by
    unfold W budget
    grind
  have hb : (k-1)*d+3 ≤ B := by
    rw [hd, show (k-1)*(m-1-k)+3 = k*(m-k+1)-(m+k-4) by grind]
    exact hi.mixed
  obtain ⟨a,b⟩ := two_bounds hi.graph hi.rows hm (by omega) d hd W (Int.le_refl _)
  have hc := coarse (by omega : 2 ≤ m) hk hd (by omega) (by omega : (k-1)*d ≤ B) a b
  have ht' : 0 ≤ t := by omega
  have h₃ := Int.mul_le_mul_of_nonneg_left a ht'
  have h₄ := Int.mul_le_mul_of_nonneg_left b ht'
  have h₅ := Int.mul_le_mul_of_nonneg_left hc ht'
  have h₆ := Int.mul_le_mul_of_nonneg_left hw (show 0 ≤ m by omega)
  exact ⟨hb, by grind, by grind, by grind⟩

def Region (m k t : Int) : Prop :=
  1 ≤ k ∧ k < m ∧ 2 ≤ t ∧
   (budget m k t < t*(m-1-k)*(m-1-k)*((k-1)*(m-1-k)+3) ∨
    8*budget m k t < 3*t*(k-1)*(m-2)*(m-1-k)*(m-1-k))

theorem exclude (hr : Region m k t) (hi : Input P H h g s m k t B) : False := by
  obtain ⟨hk,hm,ht,ha⟩ := hr
  obtain ⟨hb,hc,_,he⟩ := necessary hi hk hm ht rfl
  have hp := Int.mul_le_mul_of_nonneg_left hb
    (show 0 ≤ t*(m-1-k)*(m-1-k) from
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
  omega

/-- For t at least the cube root of m, the budget is at most
    6 k m² t³. -/
theorem ceiling (hm : 1 ≤ m) (hk : 1 ≤ k) (hl : k < m)
    (ht : 6 ≤ t) (h : m ≤ t*t*t) : budget m k t ≤ 6*k*m*m*t*t*t := by
  have hz := Int.mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ 6*t-36 by omega)
  have hp := Int.mul_le_mul_of_nonneg_left
    (show price m t + 8*t ≤ 6*t*t*t by unfold price; grind)
    (show 0 ≤ k*m*m from Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
  have ha := Int.mul_le_mul_of_nonneg_left
    (show (m-1)*(m+k-4) ≤ 2*m*m by
      have := Int.mul_nonneg (show 0 ≤ m-1 by omega) (show 0 ≤ m-k+4 by omega)
      grind)
    (show 0 ≤ 4*t*k from Int.mul_nonneg (by omega) (by omega))
  unfold budget
  grind

/-- The distance from half the original set may be sublinear.
    Any ceiling on the cube root can be used. -/
theorem root_region (hm : 180 ≤ m) (hk : 10 ≤ k) (hl : k < m)
    (ht : 6 ≤ t) (h : m ≤ t*t*t)
    (hg : 18*m*t*t < (m-1-k)*(m-1-k)) : Region m k t := by
  refine ⟨by omega,hl,by omega,Or.inr ?_⟩
  have h₁ := ceiling (by omega) (by omega) hl ht h
  have h₂ : 8*k*m ≤ 9*(k-1)*(m-2) := by
    have := Int.mul_nonneg (show 0 ≤ k-10 by omega) (show 0 ≤ m-180 by omega)
    grind
  have h₃ := Int.mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ t*((m-1-k)*(m-1-k)) from Int.mul_nonneg (by omega) (self_nn _))
  have h₄ := Int.mul_lt_mul_of_pos_left hg
    (show 0 < k*m*t from Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega))
  grind

/-- On a closed grid, 2T ≥ k(u-k+1)-(u+k-4) follows from the cut.
    There is no need for an upper bound on the number of failures. -/
theorem grid_exclude {u n T : Int} (ht : 2 ≤ t)
    (hi : Grid n k t T) (hc : k*(u-k+1)-(u+k-4) ≤ 2*T)
    (ha : k*(n+t*(t-1)*(t-2)) < t*(k*(u-k-5)-(u+k-4))) : False := by
  have h := grid hi ht
  have hp := Int.mul_le_mul_of_nonneg_left hc (show 0 ≤ t by omega)
  grind

/-- In the grid case cut at any admissible positive integer t.
    The total cost prevents short gaps from accounting for all
    the chords required by the exterior pairs. -/
def GridRegion (u k h t : Int) : Prop :=
  2 ≤ k ∧ 2 ≤ t ∧ u ≤ h ∧
  2*h ≤ t*(min u (2*(u-k))-16-2*(t-1)*(t-2))

theorem grid_width {u k h t : Int} (hr : GridRegion u k h t) : 3*t ≤ h := by
  obtain ⟨_,ht,hu,hb⟩ := hr
  have ha := Int.min_le_left u (2*(u-k))
  have hp : 0 < min u (2*(u-k))-16-2*(t-1)*(t-2) := by
    by_cases hu' : h ≤ 0
    · have hz := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ -h by omega)
      have hx := Int.mul_le_mul_of_nonneg_left
        (show min u (2*(u-k))-16-2*(t-1)*(t-2) ≤ h-16 by
          have := Int.mul_nonneg (show 0 ≤ t-1 by omega) (show 0 ≤ t-2 by omega)
          grind) (show 0 ≤ t by omega)
      exfalso
      grind
    by_cases hq : 0 < min u (2*(u-k))-16-2*(t-1)*(t-2)
    · exact hq
    have hz := Int.mul_nonneg (show 0 ≤ t by omega)
      (show 0 ≤ -(min u (2*(u-k))-16-2*(t-1)*(t-2)) by omega)
    grind
  have hz := self_nn (2*t-5)
  grind

theorem grid_region {u k h t T : Int} (hr : GridRegion u k h t)
    (hi : Grid h k t T) (hc : k*(u-k+1)-(u+k-4) ≤ 2*T) : False := by
  obtain ⟨hk,ht,_,hb⟩ := hr
  apply grid_exclude ht hi hc
  have ha := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ k by omega)
  by_cases hle : 2*k ≤ u
  · rw [show min u (2*(u-k)) = u by omega] at ha
    have h₁ := Int.mul_nonneg (show 0 ≤ t*(k-2) from Int.mul_nonneg (by omega) (by omega))
      (show 0 ≤ u-2*k by omega)
    grind
  · rw [show min u (2*(u-k)) = 2*(u-k) by omega] at ha
    have h₁ := Int.mul_pos (show 0 < t by omega) (show 0 < 2*k-u+4 by omega)
    grind

theorem four_five {u k h : Int} (hk : 2 ≤ k) (hl : 2*k ≤ u) (hu : u ≤ h)
    (hr : h ≤ 2*u-56 ∨ 2*h ≤ 5*u-200) :
    GridRegion u k h 4 ∨ GridRegion u k h 5 := by
  unfold GridRegion
  omega

theorem at_179 : GridRegion 120 59 200 5 := by unfold GridRegion; decide
theorem at_150 : GridRegion 100 50 150 5 := by unfold GridRegion; decide
theorem at_120 : GridRegion 80 40 104 4 := by unfold GridRegion; decide
theorem at_10000 : Region 10000 3545 22 := by unfold Region; decide
theorem at_125000 : Region 125000 63710 51 := by unfold Region; decide
theorem at_million : Region 8000000 5742756 201 := by unfold Region; decide

end OrchardPencil
#print axioms OrchardPencil.grid_width
#print axioms OrchardPencil.grid_region
#print axioms OrchardPencil.four_five
#print axioms OrchardPencil.necessary
#print axioms OrchardPencil.exclude
#print axioms OrchardPencil.root_region
#print axioms OrchardPencil.grid_exclude
