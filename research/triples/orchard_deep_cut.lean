import triples.orchard_deep_cut_scan

/- Standalone conditional proof of the table in deep-cut.md.
   The geometry supplies the cut counts and a witness for each proposed gap. -/
namespace OrchardDeepCut
set_option maxHeartbeats 6000000

def Energy (u r M b : Int) : Prop :=
  u*r ≤ M*(u+r) ∧
  ∃ e : Int, r*(u*u-b)*(u*u-b)+u*b*b ≤ u*r*e ∧ e ≤ u*u*u-u*r*(u-M)

def Restored (u l r b : Int) : Prop :=
  base u l+2*b-(3*l+3)*r ≤ 0

/-- The restoration condition follows from a violation and the enlarged
    real point counts, with the actual b retained in the conclusion. -/
theorem restored_of_counts {u l r b y q t z j T ans : Int}
    (hv : (u+l)*(u+l-3)+2 < 6*ans)
    (hT : 6*T ≤ u*u-b-3*z+2*j) (hj : 0 ≤ j) (hz : j ≤ z)
    (hans : ans ≤ T+y) (hnew : 2*y ≤ 2*q+2*(z-j)+l*(l-1))
    (hcharged : 2*t+6*y ≤ 2*(u+r)*(1+l)+l*(l-1)) (hmel : 3+q ≤ t) :
    Restored u l r b := by
  rw [Int.mul_assoc 2 (u+r)] at hcharged
  have eq : 2*((u+l)*(u+l-3)+2-6*ans)-(base u l+2*b-(3*l+3)*r) =
      12*(T+y-ans)+2*(u*u-b-3*z+2*j-6*T)+3*z-j+3*(t-q-3)+
      3*((u+r)*(1+l)-t-3*y+q+z-j-y+l*(l-1)) := by
    unfold base
    grind
  unfold Restored
  omega

/-- Either a translation in the proposed gap, or the data on a coset of the
    low-loss subgroup. The implication only uses closure where d forces it. -/
def Witness (m k d g M H : Int) : Prop :=
  (∃ x : Int, M < x ∧ x < H ∧ x*(m-x) ≤ d ∧ (x-2*k-2)*(m-x) ≤ g) ∨
  (∃ i : Int, 0 ≤ i ∧ i*(H-d/m-k-1) ≤ g ∧
    (d < (m-i)*(m-2*i) →
      2*i*(m-2*i-k) ≤ g ∧
      ∃ r b : Int, 0 ≤ r ∧ 0 ≤ b ∧ r*(m-i-r) ≤ b ∧
        Energy (m-i) r M b ∧ Restored (m-i) (k+i) r b))

def Input (n m k W : Int) : Prop :=
  0 ≤ W ∧ W%3 = 0 ∧
  ∃ g d : Int, 0 ≤ g ∧ g ≤ 2*f n ∧ 3*g ≤ 2*W ∧
    d ≤ m+k*(m-k+1)-f n+W ∧
    ∀ M H : Int, 0 < M → 2*M < H → H ≤ m → Witness m k d g M H

/-- The energy comparison has no table-dependent constants. -/
theorem energy {u r M b : Int}
    (hu : 0 < u) (hr : 0 ≤ r) (hm : 0 < M) (hb : 0 ≤ b)
    (he : Energy u r M b) : 9*r*(u-M) ≤ 6*b+4*u*M := by
  obtain ⟨havg,e,hlo,hhi⟩ := he
  have hUM := Int.mul_pos hu hm
  by_cases hz : r = 0
  · subst r
    rw [Int.mul_assoc 4]
    simp only [Int.mul_zero,Int.zero_mul]
    omega
  have hur := Int.mul_pos hu (show 0 < r by omega)
  have ha := Int.mul_le_mul_of_nonneg_left hhi (Int.le_of_lt hur)
  have h₁ := Int.mul_le_mul_of_nonneg_left (Int.le_trans hlo ha) (Int.le_of_lt hm)
  have h₂ := Int.mul_le_mul_of_nonneg_right havg (Int.mul_nonneg hb hb)
  have eq : u*r*(2*u*M*b-b*b-u*M*r*(u-M)) =
      M*(u*r*(u*u*u-u*r*(u-M)))-M*(r*(u*u-b)*(u*u-b)+u*b*b)+
        M*(u+r)*(b*b)-u*r*(b*b) := by grind
  have mid : 0 ≤ 2*u*M*b-b*b-u*M*r*(u-M) := by
    apply Int.nonneg_of_mul_nonneg_right _ hur
    omega
  have sq : 0 ≤ (3*b-2*u*M)*(3*b-2*u*M) := by
    rcases Int.le_total 0 (3*b-2*u*M) with h|h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have eq' : u*M*(6*b+4*u*M-9*r*(u-M)) =
      9*(2*u*M*b-b*b-u*M*r*(u-M))+(3*b-2*u*M)*(3*b-2*u*M) := by grind
  have : 0 ≤ 6*b+4*u*M-9*r*(u-M) := by
    apply Int.nonneg_of_mul_nonneg_right _ hUM
    omega
  omega

/-- Subtract three times the restored inequality before bounding b below. -/
theorem conflict {u l M r b : Int} (hc : endpoint u l M = true)
    (hm : 0 < M) (hr : 0 ≤ r) (hb : 0 ≤ b) (hcomp : r*(u-r) ≤ b)
    (he : Energy u r M b) (ht : Restored u l r b) : False := by
  obtain ⟨hu,hd,hc₀,hc₁⟩ := of_decide_eq_true hc
  have h := energy hu hr hm hb he
  unfold Restored at ht
  have hv : r ≤ radius u l M := by
    apply Int.le_trans _ (Int.le_max_right _ _)
    apply (Int.le_ediv_iff_mul_le (show 0 < 9*(u-M-l-1) by omega)).2
    have eq : r*(9*(u-M-l-1)) = 9*r*(u-M)-3*((3*l+3)*r) := by grind
    omega
  have low : margin u l r ≤ 0 := by
    have eq : margin u l r = base u l+2*(r*(u-r))-(3*l+3)*r := by
      unfold margin
      grind
    omega
  let v := radius u l M
  by_cases good : 0 ≤ 2*u-2*r-3*l-3
  · have hn := Int.mul_nonneg hr good
    unfold margin at low
    omega
  have hn := Int.mul_nonneg (show 0 ≤ v-r from Int.sub_nonneg.mpr hv)
    (show 0 ≤ 2*(v+r)-2*u+3*l+3 by unfold v; omega)
  have eq : margin u l r = margin u l v+(v-r)*(2*(v+r)-2*u+3*l+3) := by
    unfold margin
    grind
  unfold v at *
  omega

theorem from_row {n m k W : Int} {t : Row}
    (hm : 11 ≤ m) (hkg : 15 ≤ m-k)
    (hc : certify n m k t = true) (h : Input n m k W) : t.w ≤ W := by
  obtain ⟨hw,hw₀,g,d,hg,hgf,hgw,hd,halt⟩ := h
  apply Classical.byContradiction
  intro hn
  rcases Bool.or_eq_true_iff.mp hc with hz|hcert
  · have := of_decide_eq_true hz
    omega
  obtain ⟨hcert,hx⟩ := Bool.and_eq_true_iff.mp hcert
  obtain ⟨hz,hep⟩ := Bool.and_eq_true_iff.mp hcert
  obtain ⟨_,ht₀,hM,hH,ht,_,h₆,h₅,h₂,hs⟩ := of_decide_eq_true hz
  have hw' : W ≤ t.w-3 := by omega
  have hd' : d ≤ failures n m k t.w := by unfold failures; omega
  have hg' : g ≤ defects n t.w := by unfold defects; omega
  rcases halt t.M t.H hM hH ht with ⟨x,hlo,hhi,ha,hb⟩|⟨i,hi,hout,hclose⟩
  · have := of_decide_eq_true (List.all_eq_true.mp hx x (belongs (by omega) (by omega)))
    omega
  have hdiv := Int.ediv_le_ediv (show 0 < m by omega) hd'
  have hcost : 0 < t.H-d/m-k-1 := by omega
  have hi₅ : i ≤ 5 := by
    by_cases hit : 6 ≤ i
    · have := Int.mul_le_mul_of_nonneg_right hit (Int.le_of_lt hcost)
      omega
    omega
  have hclosed : d < (m-i)*(m-2*i) := by
    have := Int.mul_le_mul (show m-5 ≤ m-i by omega)
      (show m-10 ≤ m-2*i by omega) (by omega) (by omega)
    omega
  obtain ⟨hcross,r,b,hr,hb,hcomp,he,hrestore⟩ := hclose hclosed
  have hi₁ : i ≤ 1 := by
    by_cases hit : 2 ≤ i
    · have hp := Int.mul_nonneg (show 0 ≤ i-2 by omega)
        (show 0 ≤ m-k-2*i-4 by omega)
      have eq : 2*i*(m-2*i-k) = 4*(m-k-4)+2*((i-2)*(m-k-2*i-4)) := by grind
      omega
    omega
  have hi' : i ≤ t.s := by
    rcases hs with hl|⟨hl,hgap⟩
    · omega
    by_cases hi0 : 1 ≤ i
    · have := Int.mul_le_mul_of_nonneg_right hi0 (Int.le_of_lt hcost)
      omega
    omega
  exact conflict (List.all_eq_true.mp hep i (belongs hi hi')) hM hr hb hcomp he hrestore

/-- Entry theorem. The four integer parameters are the total, smooth count,
    remaining count and loss. -/
theorem bound {n m k W : Int} (hl : 120 ≤ n) (hh : n ≤ 150)
    (hs : n = m+k) (h₁ : 3*k ≤ m) (h₂ : m < 4*k+14)
    (h : Input n m k W) : target n m ≤ W :=
  from_row (by omega) (by omega) (certified hl hh hs h₁ h₂) h

/-- Use the zero extension of the table outside its recorded range. -/
theorem bound_or_zero {n m k W : Int} (hs : n = m+k) (hw : 0 ≤ W)
    (hi : 120 ≤ n → n ≤ 150 → 3*k ≤ m → m < 4*k+14 → Input n m k W) :
    target n m ≤ W := by
  by_cases inRange : 120 ≤ n ∧ n ≤ 150 ∧ 3*(n-m) ≤ m ∧ m < 4*(n-m)+14
  · have hl : 120 ≤ n := by omega
    have hh : n ≤ 150 := by omega
    have h₁ : 3*k ≤ m := by omega
    have h₂ : m < 4*k+14 := by omega
    exact bound hl hh hs h₁ h₂ (hi hl hh h₁ h₂)
  unfold target row
  rw [ite_eq_right inRange]
  exact hw

/-- A constructor from the internal cut. Here a and a' count unordered
    defects, Y counts pure exterior triples, and h is the number of triples
    above the first violating count. B counts both orders of heavy pairs. -/
theorem input_of_cut {n m k W a a' z Y h B d : Int}
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hz : 0 ≤ z) (hY : 0 ≤ Y) (hh : 0 ≤ h)
    (hf : a+a'+z+3*h = f n) (hB : B = k*(m-k+1)+6*Y+2*a'-z)
    (hw : W = 3*(a+a')+6*Y+3*h) (hd : d ≤ m+B+2*a)
    (hgeo : ∀ M H : Int, 0 < M → 2*M < H → H ≤ m → Witness m k d (2*a) M H) :
    Input n m k W :=
  ⟨by omega,by omega,2*a,d,by omega,by omega,by omega,by omega,hgeo⟩

end OrchardDeepCut
#print axioms OrchardDeepCut.restored_of_counts
#print axioms OrchardDeepCut.energy
#print axioms OrchardDeepCut.conflict
#print axioms OrchardDeepCut.bound
#print axioms OrchardDeepCut.bound_or_zero
#print axioms OrchardDeepCut.input_of_cut
