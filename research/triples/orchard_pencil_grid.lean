import triples.orchard_pencil_shift
import triples.orchard_pencil_bound

/- Retain a grid position on every used arc, and round the
   bound separately at each exterior point. -/
namespace OrchardPencil
open OrchardLosses
set_option maxHeartbeats 3200000

variable {h k u t T z : Int}

structure Marked (h t T : Int) : Prop where
  data : ∃ (L : List Int) (r : Int), r ≤ 3 ∧ T ≤ (L.length:Int)+r ∧
    2*total L id+r ≤ h ∧ Codes L [()] t

def allowance (h t : Int) := h+6*t-3+t*(t-1)*(t-2)

theorem marked_bound (ht : 2 ≤ t) (hm : Marked h t T) :
    2*t*T ≤ allowance h t := by
  obtain ⟨L,r,hr,hm,hg,hc⟩ := hm.data
  have hb : Bins L 3 t := by simpa using grid_bins hc
  have hp := rank_sum hb ht
  have h₁ := Int.mul_le_mul_of_nonneg_left hm (show 0 ≤ t by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*t-1 by omega)
  unfold allowance
  grind

/-- This condition allows at most z marks at any one exterior point. -/
def Rounded (u k h t z : Int) : Prop :=
  2 ≤ k ∧ 2*k ≤ u ∧ u ≤ h ∧ 2 ≤ t ∧ 3*t ≤ h ∧
  4*z ≤ u-3 ∧ allowance h t < 2*t*(z+1)

theorem limit (hr : Rounded u k h t z) (hm : Marked h t T) : T ≤ z := by
  obtain ⟨_,_,_,ht,_,_,hb⟩ := hr
  have hp := marked_bound ht hm
  by_cases h : T ≤ z
  · exact h
  have := Int.mul_le_mul_of_nonneg_left (show z+1 ≤ T by omega)
    (show 0 ≤ 2*t by omega)
  omega

theorem cut_strict (hk : 2 ≤ k) (hl : 2*k ≤ u) (hz : 4*z ≤ u-3) :
    2*k*z < k*(u-k+1)-(u+k-4) := by
  by_cases h : u=2*k
  · have hp := Int.mul_le_mul_of_nonneg_left (show 4*z ≤ u-4 by omega)
      (show 0 ≤ k by omega)
    subst u
    grind
  · have hp := Int.mul_le_mul_of_nonneg_left hz (show 0 ≤ k by omega)
    have := Int.mul_nonneg (show 0 ≤ k-2 by omega) (show 0 ≤ u-2*k-1 by omega)
    grind

theorem exclude_rounded {X : List Int} (hr : Rounded u k h t z)
    (hs : (X.length:Int)=k) (hm : ∀ v ∈ X, Marked h t v)
    (hc : k*(u-k+1)-(u+k-4) ≤ 2*total X id) : False := by
  have hp : total X id ≤ total X (fun _ => z) := by
    apply total_le
    intro v hv
    exact limit hr (hm v hv)
  rw [total_const,hs] at hp
  obtain ⟨hk,hl,_,_,_,hz,_⟩ := hr
  have := cut_strict hk hl hz
  grind

/-- In particular all grids of density at least four fifths work
    with only 63 originals in the grid. -/
theorem dense (hk : 2 ≤ k) (hl : 2*k ≤ u) (hu : 63 ≤ u)
    (ha : u ≤ h) (hb : 4*h ≤ 5*u) :
    Rounded u k h 4 ((u-3)/4) := by
  unfold Rounded allowance
  omega

theorem large_grid (hk : 2 ≤ k) (hl : 2*k ≤ u)
    (ht : 2 ≤ t) (ha : u ≤ h) (hw : 3*t ≤ h)
    (hb : h ≤ 2*t*((u-3)/4+1)-6*t+2-t*(t-1)*(t-2)) :
    Rounded u k h t ((u-3)/4) := by
  refine ⟨hk,hl,ha,ht,hw,by omega,?_⟩
  unfold allowance
  omega

theorem grid96 : Rounded 64 32 82 4 15 := by unfold Rounded allowance; decide
theorem grid120 : Rounded 80 40 114 4 19 := by unfold Rounded allowance; decide
theorem grid150 : Rounded 100 50 162 5 24 := by unfold Rounded allowance; decide
theorem grid179 : Rounded 120 59 212 5 29 := by unfold Rounded allowance; decide

end OrchardPencil
#print axioms OrchardPencil.marked_bound
#print axioms OrchardPencil.exclude_rounded
#print axioms OrchardPencil.large_grid
#print axioms OrchardPencil.dense
#print axioms OrchardPencil.grid96
#print axioms OrchardPencil.grid179
