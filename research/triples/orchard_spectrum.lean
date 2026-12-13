import triples.orchard_reflect
import triples.orchard_quarter

/- Restore a whole closed coset, counting ordinary pairs using the
   original defect graph and reserving the lost outsider-hole pairs.
   Spectral is the numerical conclusion of the character argument. -/
namespace OrchardSpectrum
open OrchardQuarter
set_option maxHeartbeats 1600000

def Spectral (u r d D : Int) : Prop :=
  (70*D)*(u+r) ≥ u*r*(70*u-99*d)

/-- The old exact triples with two retained points give a lower
    bound for q. Each chord in q also loses a candidate ordinary pair. -/
theorem restore_bound {u l r D b z f g e H q t : Int}
    (hB : 6*b ≤ u*u-D-3*z+2*f)
    (hH : u*(u-1) ≤ 6*b+2*H+g) (hq : H ≤ q+z-f)
    (he : e ≤ u+l-4) (hg : g ≤ 2*e)
    (ht : 2*t ≤ 2*e-g+2*(u+r)+2*(r*l)-2*q) (hm : 3+q ≤ t) :
    D+z ≤ 4*u+2*l-11+(l+1)*r := by
  rw [show u*(u-1)=u*u-u by grind] at hH
  rw [show (l+1)*r=r*l+r by grind]
  omega

/-- The possible large root is cut off by the spectral lower bound. -/
theorem tiny {u l r D : Int} (hk : 3*l+16 ≤ u)
    (ha : D ≤ 4*u+2*l-11+(l+1)*r)
    (hb : (l+8)*r ≤ D) (hc : r*(u-r) ≤ D) : r ≤ 7 := by
  rw [show (l+8)*r=(l+1)*r+7*r by grind] at hb
  apply Classical.byContradiction
  intro hh
  have hp := Int.mul_nonneg (show 0 ≤ r-8 by omega) (show 0 ≤ u-r-l-9 by omega)
  have he : (r-8)*(u-r-l-9) = r*(u-r)-(l+1)*r-8*(u-l-9) := by grind
  omega

theorem finish {u l r : Int} (hu : 60 ≤ u) (hl : 1 ≤ l)
    (hr : 0 ≤ r) (hk : 3*l+16 ≤ u) (ht : r ≤ 7) : 0 < OrchardQuarter.insert u l r := by
  unfold OrchardQuarter.insert
  have he : 2*l*(u-l-18)-4+r*(u-r-6*l-12) =
      2*l*(u-l-39)+6*l*(7-r)+r*(u-r-12)-4 := by grind
  have hp := Int.mul_le_mul (show 2 ≤ 2*l by omega) (show 6 ≤ u-l-39 by omega)
    (by omega) (by omega)
  have hq := Int.mul_nonneg (show 0 ≤ 6*l by omega) (show 0 ≤ 7-r by omega)
  have hy := Int.mul_nonneg hr (show 0 ≤ u-r-12 by omega)
  omega

theorem exclude {u l r d D : Int} (hu : 60 ≤ u) (hl : 1 ≤ l)
    (hr : 0 ≤ r) (hk : 3*l+16 ≤ u) (hp : Spectral u r d D)
    (hc : r*(u-r) ≤ D) (ha : D ≤ 4*u+2*l-11+(l+1)*r)
    (hd : 70*D ≤ u*(70*(u-l-8)-99*d))
    (hi : OrchardQuarter.insert u l r ≤ 0) : False := by
  have hb : (l+8)*r ≤ D := by
    unfold Spectral at hp
    have h := Int.mul_le_mul_of_nonneg_right hd hr
    have he : 70*u*(D-(l+8)*r) =
        (70*D)*(u+r) - u*r*(70*u-99*d)
        + (u*(70*(u-l-8)-99*d))*r - 70*D*r := by grind
    apply Int.le_of_mul_le_mul_left _ (show 0 < 70*u by omega)
    rw [show 70*u*D=70*u*((l+8)*r)+70*u*(D-(l+8)*r) by grind]
    omega
  exact (Int.not_lt.mpr hi) (finish hu hl hr hk (tiny hk ha hb hc))

theorem local_rows {u l d D : Int} (hu : 60 ≤ u) (hl : 1 ≤ l)
    (hk : 100*(l+8) ≤ 31*u) (hd : 7*d ≤ 2*u) (hD : D ≤ u*d) :
    3*d < u ∧ 3*l+16 ≤ u ∧ 70*D ≤ u*(70*(u-l-8)-99*d) := by
  have hp := Int.mul_le_mul_of_nonneg_left (show 70*d ≤ 70*(u-l-8)-99*d by omega)
    (show 0 ≤ u by omega)
  rw [show u*(70*d) = 70*(u*d) by grind] at hp
  omega

/-- If x was left outside a closed coset, pairing it with the
    retained set costs defects in both orders. -/
theorem outside {m k s a : Int} (hk : 1 ≤ k) (hm : 3*k+20 ≤ m)
    (hs : a ≤ s) (hc : 3*k+4*s < m)
    (hg : 2*(a*(m-2*a-k)) ≤ 2*(m+k-4)) : a ≤ 1 := by
  apply Classical.byContradiction
  intro hn
  have hp := Int.mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ m-2*a-k-4 by omega)
  have he : (a-2)*(m-2*a-k-4)=a*(m-2*a-k)-2*(m-k-4) := by grind
  omega

/-- A set of good rows can generate a larger coset. Refill every
    original in the coset before using the character estimate. -/
theorem trimmed {m k a u l d D : Int} (hk : 1 ≤ k) (hm : 3*k+20 ≤ m)
    (hm' : 61 ≤ m) (ha : 0 ≤ a) (ha' : a ≤ 1) (hu : u=m-a) (hl : l=k+a)
    (hD : D+2*(a*(m-2*a-k)) ≤ u*(k+1)+2*(m+k-4))
    (hd : 99*d ≤ 70*(m-2*k-13)) :
    60 ≤ u ∧ 1 ≤ l ∧ 3*l+16 ≤ u ∧ 70*D ≤ u*(70*(u-l-8)-99*d) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  have hb : D ≤ u*(k+5-2*a) := by
    have h : a=0 ∨ a=1 := by omega
    rcases h with rfl | rfl
    · simp only [Int.zero_mul, Int.mul_zero, Int.add_zero, Int.sub_zero] at hD ⊢
      have he : u*(k+5)=u*(k+1)+4*u := by grind
      omega
    · have he : u*(k+5-2*1)=u*(k+1)+2*u := by grind
      rw [Int.one_mul] at hD
      omega
  have hp := Int.mul_le_mul_of_nonneg_left
    (show 70*(k+5-2*a) ≤ 70*(u-l-8)-99*d by omega) (show 0 ≤ u by omega)
  rw [show u*(70*(k+5-2*a))=70*(u*(k+5-2*a)) by grind] at hp
  omega

/-- s counts rows strictly above t. Only its aggregate budget is
    used. A single t must work, with no search over configurations. -/
def tails (s : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => tails s n+s n

theorem tail_lower (m k : Int) (s : Nat → Int) (p : Nat)
    (h : ∀ t : Nat, t < p → m ≤ 3*(k+1+t)+4*s t) :
    p*(2*(m-3*k)-3*((p:Int)+1)) ≤ 8*tails s p := by
  induction p with
  | zero => simp [tails]
  | succ p ih =>
    have hx := h p (by omega)
    have hi := ih (fun t ht => h t (by omega))
    simp only [tails, Int.natCast_add, Int.natCast_one]
    have he : ((p:Int)+1)*(2*(m-3*k)-3*((p:Int)+1+1)) =
        p*(2*(m-3*k)-3*((p:Int)+1))+2*(m-3*(k+1+p)) := by grind
    omega

theorem choose_trim {m k : Int} {s : Nat → Int} {p : Nat}
    (h : tails s p ≤ 2*(m+k-4))
    (hb : 16*(m+k-4) < p*(2*(m-3*k)-3*((p:Int)+1)))
    (hd : 99*(k+p) ≤ 70*(m-2*k-13)) :
    ∃ t : Nat, t < p ∧ 3*(k+1+t+s t) < m-s t ∧ 99*(k+1+t) ≤ 70*(m-2*k-13) := by
  apply Classical.byContradiction
  intro hn
  have h' : ∀ t : Nat, t < p → m ≤ 3*(k+1+t)+4*s t := by
    intro t ht
    apply Classical.byContradiction
    intro hh
    exact hn ⟨t, ht, by omega, by omega⟩
  have hv := tail_lower m k s p h'
  omega

/-- A single linear test. Small values use the quarter theorem. -/
theorem linear {m k : Int} (hk : 1 ≤ k) (h : 239*k+10200 ≤ 70*m) :
    OrchardQuarter.Region m k ∨
    (61 ≤ m ∧ 3*k+20 ≤ m ∧
     16*(m+k-4) < 92*(2*(m-3*k)-3*(92+1)) ∧
     99*(k+92) ≤ 70*(m-2*k-13)) := by
  unfold OrchardQuarter.Region
  omega

/-- The parameter-only local certificate, with the total or rowwise
    cap on failures, whichever is better. -/
def Local (m k d : Int) : Prop :=
  60 ≤ m ∧ 1 ≤ k ∧ 3*k+16 ≤ m ∧ 3*d < m ∧
  70*min (m*d) (OrchardQuarter.cap m k) ≤ m*(70*(m-k-8)-99*d)

theorem local_exclude {m k r d D : Int} (h : Local m k d)
    (hr : 0 ≤ r) (hp : Spectral m r d D) (hc : r*(m-r) ≤ D)
    (ha : D ≤ 4*m+2*k-11+(k+1)*r) (hb : D ≤ m*d) (hD : D ≤ OrchardQuarter.cap m k)
    (hi : OrchardQuarter.insert m k r ≤ 0) : False := by
  unfold Local at h
  exact exclude h.1 h.2.1 hr h.2.2.1 hp hc ha (by omega) hi

#print axioms OrchardSpectrum.linear
#print axioms OrchardSpectrum.local_exclude
#print axioms OrchardSpectrum.restore_bound
#print axioms OrchardSpectrum.exclude
#print axioms OrchardSpectrum.local_rows
#print axioms OrchardSpectrum.outside
#print axioms OrchardSpectrum.trimmed
#print axioms OrchardSpectrum.choose_trim
end OrchardSpectrum
