import triples.orchard_uniform

/- A size-independent region for the cubic model.
   Arithmetic in ordered pairs, including both ends of an internal defect.
   No bounded search or rank tables. -/
namespace OrchardQuarter
set_option maxHeartbeats 1600000

def Region (m k : Int) : Prop := 70 ≤ m ∧ 1 ≤ k ∧ 4*k+14 ≤ m

def cap (m k : Int) := m*(k+3)+2*k-8

theorem old_inside (m k : Int) (h : OrchardLosses.Small m k) : Region m k := by
  unfold Region
  unfold OrchardLosses.Small at h
  omega

theorem budget {m k : Int} (h : Region m k) :
    4*cap m k + 60 ≤ m*m ∧ cap m k < m*(k+4) := by
  unfold Region at h
  unfold cap
  have h₁ := Int.mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m-4*k-14 by omega)
  have he : m*m - 4*(m*(k+3)+2*k-8)-60 = m*(m-4*k-14)+2*(m-4*k-14) := by grind
  have ht : m*(k+4) = m*(k+3)+m := by grind
  omega

/-- Two disjoint rectangles imply a forbidden interval. -/
theorem split {m k x : Int} (h : Region m k)
    (h₁ : (m-x)*x ≤ cap m k) (h₂ : (m-x)*(x-2*k-2) ≤ 2*(m+k-4)) :
    2*x ≤ m-8 ∨ m-5 ≤ x := by
  have hb := (budget h).1
  unfold Region at h
  apply Classical.byContradiction
  intro hn
  have hx : m+8 ≤ 2*x := by
    apply Classical.byContradiction
    intro hc
    have hp := Int.mul_nonneg (show 0 ≤ 7+2*x-m by omega) (show 0 ≤ 7+m-2*x by omega)
    have he : (7+2*x-m)*(7+m-2*x) = 49-m*m+4*((m-x)*x) := by grind
    omega
  have hp := Int.mul_nonneg (show 0 ≤ m-x-6 by omega) (show 0 ≤ x-2*k-2-9 by omega)
  have he : (m-x-6)*(x-2*k-2-9) = (m-x)*(x-2*k-2)-9*m+3*x+12*k+66 := by grind
  omega

theorem low_add {m x y z : Int} (hx : 2*x ≤ m-8) (hy : 2*y ≤ m-8)
    (hz : z ≤ x+y) (h : 2*z ≤ m-8 ∨ m-5 ≤ z) : 2*z ≤ m-8 := by omega

/-- An outlier costs a row of defective partners. Transpose the
    outlier rows as well, refunding at most s(s-1) ordered entries. -/
theorem outliers {m k s : Int} (h : Region m k) (hs : 0 ≤ s)
    (h₁ : s*(m-2*k-9) ≤ 2*(m+k-4))
    (h₂ : 2*(s*(m-2*k-9))-s*(s-1) ≤ 2*(m+k-4)) :
    s ≤ 2 ∧ cap m k < (m-s)*(m-2*s) := by
  have hb := (budget h).1
  unfold Region at h
  have h4 : s ≤ 4 := by
    apply Classical.byContradiction
    intro hc
    have hp := Int.mul_le_mul_of_nonneg_right (show 5 ≤ s by omega)
      (show 0 ≤ m-2*k-9 by omega)
    omega
  have h2 : s ≤ 2 := by
    apply Classical.byContradiction
    intro hc
    have hp := Int.mul_le_mul_of_nonneg_right (show 3 ≤ s by omega)
      (show 0 ≤ m-2*k-9 by omega)
    have hq := Int.mul_le_mul h4 (show s-1 ≤ 3 by omega) (by omega) (by omega)
    omega
  have hp := Int.mul_le_mul (show m ≤ 2*(m-s) by omega)
    (show m ≤ 2*(m-2*s) by omega) (by omega) (by omega)
  have he : 2*(m-s)*(2*(m-2*s)) = 4*((m-s)*(m-2*s)) := by grind
  omega

theorem trim {m k s u D : Int} (h : Region m k) (hu : u = m-s)
    (hs : 0 ≤ s) (hs' : s ≤ 2) (hd : D+2*s*(u-s) ≤ cap m k) :
    68 ≤ u ∧ 4*(k+s) ≤ u-4 ∧ 4*D ≤ u*u ∧ D ≤ u*(k+s+3)+2*(k+s)-8 := by
  have hb := (budget h).1
  unfold Region at h
  have hp := Int.mul_nonneg hs (show 0 ≤ 6*u-9*s by omega)
  have hq := Int.mul_nonneg hs (show 0 ≤ 3*u-k-1-2*s by omega)
  have he : u*u-m*m+4*(2*s*(u-s)) = s*(6*u-9*s) := by
    rw [show m=u+s by omega]
    grind
  have hf : u*(k+s+3)+2*(k+s)-8-cap m k+2*s*(u-s) = s*(3*u-k-1-2*s) := by
    unfold cap
    rw [show m=u+s by omega]
    grind
  omega

/-- Counting equal sums on the retained set and the missing points
    separately, then counting differences with loss at most M. -/
def Energy (u r D M : Int) : Prop :=
  u*u*r*r*(u-M) ≤ 2*r*u*u*D-(u+r)*D*D

theorem density {u r D M : Int} (hu : 0 < u) (hr : 0 ≤ r) (hd : 0 ≤ D)
    (hm : 2*M ≤ u) (hc : r*(u-r) ≤ D) (he : Energy u r D M) :
    7*(u*r) ≤ 20*D := by
  by_cases h : 20*r ≤ 13*u
  · have hp := Int.mul_nonneg hr (show 0 ≤ 13*u-20*r by omega)
    have hq : r*(13*u-20*r) = 20*(r*(u-r))-7*(u*r) := by grind
    omega
  unfold Energy at he
  have hp := Int.mul_nonneg (show 0 ≤ u-2*M by omega)
    (Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ u) hr) (Int.mul_nonneg (by omega : 0 ≤ u) hr))
  have hq := Int.mul_nonneg (show 0 ≤ 20*r-13*u by omega)
    (Int.mul_nonneg hd hd)
  have hh : 20*(2*r*u*u*D-(u+r)*D*D-u*u*r*r*(u-M)) +
      10*((u-2*M)*((u*r)*(u*r))) + (20*r-13*u)*(D*D) =
      u*(40*(u*r)*D-10*((u*r)*(u*r))-33*(D*D)) := by grind
  have hf : 0 ≤ 40*(u*r)*D-10*((u*r)*(u*r))-33*(D*D) :=
    Int.le_of_mul_le_mul_left (by rw [Int.mul_zero]; omega) hu
  apply Classical.byContradiction
  intro hn
  have h₁ := Int.mul_pos (show 0 < 7*(u*r)-20*D by omega)
    (show 0 < 569*(u*r)-660*D by omega)
  have h₂ := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ u) hr) (Int.mul_nonneg (by omega : 0 ≤ u) hr)
  have h₃ : (7*(u*r)-20*D)*(569*(u*r)-660*D)+17*((u*r)*(u*r)) =
      -400*(40*(u*r)*D-10*((u*r)*(u*r))-33*(D*D)) := by grind
  omega

/-- Keep the actual failure count when restoring every hole. -/
def restore (u l r D : Int) := u*l-l*l-9*u-3*l+13+2*D-(3*l+3)*r

def insert (u l r : Int) := 2*l*(u-l-18)-4+r*(u-r-6*l-12)

theorem augmented {u l r y q t z f D b n ans : Int}
    (hn : n = u+l) (hB : 6*b ≤ u*u-D-3*z+2*f)
    (hf : 0 ≤ f) (hz : f ≤ z) (ha : ans ≤ b+y)
    (hnew : 2*y ≤ 2*q+2*(z-f)+l*(l-1))
    (hcharged : 2*t+6*y ≤ 2*(u+r)*(1+l)+l*(l-1))
    (hmel : 3+q ≤ t) :
    restore u l r D ≤ 2*(n*(n-3)+2-6*ans) := by
  subst n
  rw [Int.mul_assoc 2 (u+r)] at hcharged
  have eq : 2*((u+l)*(u+l-3)+2-6*ans)-restore u l r D =
      12*(b+y-ans)+2*(u*u-D-3*z+2*f-6*b)+3*z-f+3*(t-q-3)+
      3*((u+r)*(1+l)-t-3*y+q+z-f-y+l*(l-1)) := by
    unfold restore
    grind
  omega

theorem few {u l r D : Int} (hu : 68 ≤ u) (hl : 1 ≤ l) (hs : l ≤ 11)
    (hr : 0 ≤ r) (hc : r*(u-r) ≤ D) (hd : D ≤ u*(l+3)+2*l-8)
    (he : 7*(u*r) ≤ 20*D) : 0 < insert u l r := by
  have ht := Int.mul_le_mul_of_nonneg_left (show l+3 ≤ 14 by omega)
    (show 0 ≤ u by omega)
  have h40 : r ≤ 40 := by
    apply Classical.byContradiction
    intro hn
    have hp := Int.mul_le_mul_of_nonneg_left (show 41 ≤ r by omega)
      (show 0 ≤ u by omega)
    omega
  have h21 : r ≤ 21 := by
    apply Classical.byContradiction
    intro hn
    have hp := Int.mul_nonneg (show 0 ≤ r-22 by omega) (show 0 ≤ u-r-22 by omega)
    have eq : (r-22)*(u-r-22) = r*(u-r)-22*u+484 := by grind
    omega
  unfold insert
  have hp := Int.mul_le_mul_of_nonneg_left (show 39 ≤ u-l-18 by omega)
    (show 0 ≤ 2*l by omega)
  by_cases h : 0 ≤ u-r-6*l-12
  · have hq := Int.mul_nonneg hr h
    omega
  · have hq := Int.mul_nonneg (show 0 ≤ 21-r by omega) (show 0 ≤ -(u-r-6*l-12) by omega)
    have eq : (21-r)*(-(u-r-6*l-12)) = r*(u-r-6*l-12)-21*(u-r-6*l-12) := by grind
    omega

theorem many {u l r D : Int} (hu : 68 ≤ u) (hl : 12 ≤ l) (hs : 4*l ≤ u-4)
    (hr : 0 ≤ r) (hd : 4*D ≤ u*u) (he : 7*(u*r) ≤ 20*D) :
    0 < restore u l r D := by
  have hv : 7*r ≤ 5*u := by
    apply Int.le_of_mul_le_mul_left _ (show 0 < u by omega)
    rw [show u*(7*r)=7*(u*r) by grind, show u*(5*u)=5*(u*u) by grind]
    omega
  have ha := Int.mul_nonneg (show 0 ≤ l-12 by omega) (show 0 ≤ u-l-15 by omega)
  have hb : (l-12)*(u-l-15) = u*l-l*l-9*u-3*l+13-(3*u-167) := by grind
  by_cases h : 0 ≤ 7*u-30*l-30
  · have hp := Int.mul_nonneg h hr
    have eq : 10*restore u l r D =
        10*(u*l-l*l-9*u-3*l+13)+(7*u-30*l-30)*r+(20*D-7*(u*r)) := by
      unfold restore
      grind
    omega
  · have hp := Int.mul_nonneg (show 0 ≤ 5*u-7*r by omega) (show 0 ≤ 30*l+30-7*u by omega)
    have hq := Int.mul_nonneg (show 0 ≤ u-4-4*l by omega) (show 0 ≤ 39*u+28*l+56 by omega)
    have h₁ := Int.mul_nonneg (show 0 ≤ u-68 by omega) (show 0 ≤ 17*u+8 by omega)
    have eq : 560*restore u l r D =
        5*((u-68)*(17*u+8)+2224+(u-4-4*l)*(39*u+28*l+56))+
        8*((5*u-7*r)*(30*l+30-7*u))+56*(20*D-7*(u*r)) := by
      unfold restore
      grind
    omega

/-- The same exclusion works with no ambient size cutoff on n.
    s smooth outliers are included among the l insertions. -/
theorem exclude {m k s u r D M : Int} (h : Region m k)
    (hs : 0 ≤ s) (hs' : s ≤ 2) (hu : u = m-s) (hr : 0 ≤ r) (hd : 0 ≤ D)
    (hm : 2*M ≤ m-8) (hc : r*(u-r) ≤ D) (he : Energy u r D M)
    (hf : D+2*s*(u-s) ≤ cap m k)
    (hi : insert u (k+s) r ≤ 0) (ha : restore u (k+s) r D ≤ 0) : False := by
  obtain ⟨hu',hl,hB,hD⟩ := trim h hu hs hs' hf
  have hp := density (by omega : 0 < u) hr hd (by omega : 2*M ≤ u) hc he
  unfold Region at h
  by_cases ht : k+s ≤ 11
  · have hv := few hu' (by omega : 1 ≤ k+s) ht hr hc hD hp
    omega
  · have hv := many hu' (by omega : 12 ≤ k+s) hl hr hB hp
    omega

#print axioms OrchardQuarter.split
#print axioms OrchardQuarter.outliers
#print axioms OrchardQuarter.density
#print axioms OrchardQuarter.augmented
#print axioms OrchardQuarter.exclude
end OrchardQuarter
