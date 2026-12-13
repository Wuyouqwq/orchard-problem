import Std

namespace OrchardPolyfan
open Lean.Grind

variable {K : Type} [CommRing K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- Two consecutive extensions remain on the same closed side of the
    separating support. The determinant of their first two coordinates
    is strictly positive. -/
theorem separates {s t a b h d e : K} (hs : 0 < s) (ht : 0 < t)
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (hd : b*t+h ≤ s*d) (he : a*s+h ≤ t*e) : a*b < d*e := by
  have h₁ : b*t < s*d := by grind
  have h₂ : a*s < t*e := by grind
  have h₃ := OrderedRing.mul_pos hb ht
  have h₄ := OrderedRing.mul_pos ha hs
  have h₅ := OrderedRing.mul_lt_mul_of_pos_right h₁ h₄
  have h₆ := OrderedRing.mul_lt_mul_of_pos_right h₂ (show 0 < s*d by grind)
  apply Classical.byContradiction
  intro h
  have h₇ := OrderedRing.mul_le_mul_of_nonneg_right (show d*e ≤ a*b by grind)
    (show 0 ≤ s*t from Std.le_of_lt (OrderedRing.mul_pos hs ht))
  grind

set_option maxHeartbeats 1000000

section Coordinates
variable {R : Type} [CommRing R]
abbrev Vec (R : Type) := R × R × R

def det (a b c : Vec R) : R :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1) +
  a.2.1*(b.2.2*c.1-b.1*c.2.2) +
  a.2.2*(b.1*c.2.1-b.2.1*c.1)

def tPoint (x z : R) : Vec R := (x,x-z-1,x)
def qPoint (x y z : R) : Vec R := (z-x-y,-y-1,x*y-y+z)
def sPoint (x z u : R) : Vec R := (0,x-z-1,x*(1-u))

/-- The five incidences needed to locate T, S and Q in the square frame. -/
theorem positions (x y z u : R) :
    det (0,-1,x) (-1,-1,z) (tPoint x z) = 0 ∧
    det (1,0,1) (1,1,1) (tPoint x z) = 0 ∧
    det (1,0,1) (0,-1,x) (qPoint x y z) = 0 ∧
    det (-1,0,y) (-1,-1,z) (qPoint x y z) = 0 ∧
    det (tPoint x z) (1,0,u) (sPoint x z u) = 0 := by
  simp only [det, tPoint, qPoint, sPoint]
  grind

def incidence (x y z u d : R) : R :=
  det (qPoint x y z) (sPoint x z u) (z-x-y,z-x-y,d)

theorem factorization (x y z u d : R) :
    incidence x y z u d =
      (x+y-z)*((x-z-1)*(-d+u*x+x*y-x-y+z)) := by
  simp only [incidence, det, qPoint, sPoint]
  grind

end Coordinates

private theorem cancelLeft {x y : K} (hx : x ≠ 0) (h : x*y = 0) : y = 0 := by
  apply Classical.byContradiction
  intro hy
  by_cases a : x > 0
  · by_cases b : y > 0
    · have := OrderedRing.mul_pos a b
      grind
    · have := OrderedRing.mul_pos a (show 0 < -y by grind)
      grind
  · by_cases b : y > 0
    · have := OrderedRing.mul_pos (show 0 < -x by grind) b
      grind
    · have := OrderedRing.mul_pos (show 0 < -x by grind) (show 0 < -y by grind)
      grind

/-- Two triangular fans share the same point on the diagonal. -/
theorem synchronize {x y z u v d : K}
    (h : x+y-z ≠ 0) (hx : x-z-1 ≠ 0) (hy : y-z-1 ≠ 0)
    (h₁ : incidence x y z u d = 0) (h₂ : incidence y x z v d = 0) :
    u*x = v*y := by
  rw [factorization] at h₁ h₂
  have := cancelLeft hx (cancelLeft h h₁)
  have := cancelLeft hy (cancelLeft (show y+x-z ≠ 0 by grind) h₂)
  grind

theorem synchronizeSigns {x y u v : K}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 ≤ u) (hv : v ≤ 0)
    (h : u*x = v*y) : u = 0 ∧ v = 0 := by
  have := OrderedRing.mul_le_mul_of_nonneg_right hv (Std.le_of_lt hy)
  have := OrderedRing.mul_le_mul_of_nonneg_right hu (Std.le_of_lt hx)
  have h₁ : u*x = 0 := by grind
  have h₂ : v*y = 0 := by grind
  exact ⟨cancelLeft (show x ≠ 0 by grind) (by grind), cancelLeft (show y ≠ 0 by grind) (by grind)⟩

/-- The two ordinary vertices on one quadrilateral force a fourth support. -/
theorem sharedHeight {x y z p q : K}
    (hx : 0 < x) (h₁ : p*y = y-z-1) (h₂ : q*x = x-z-1)
    (h₃ : (1-x)*p = 1) : q = 1+y*p := by
  have := congrArg (fun t => t*y) h₃
  have := congrArg (fun t => t*x) h₁
  have := cancelLeft (show x ≠ 0 by grind) (show x*(q-(1+y*p)) = 0 by grind)
  grind

/-- The two ordinary vertices on different rays force the wrong order. -/
theorem wrongOrder {x y z p q : K}
    (hxy : x < y) (h₁ : (1-x)*p = 1)
    (h₂ : p*x = x-z-1) (h₃ : q = y-z) : p < q := by
  grind

#print axioms separates
#print axioms positions
#print axioms factorization
#print axioms synchronize
#print axioms synchronizeSigns
#print axioms sharedHeight
#print axioms wrongOrder
end OrchardPolyfan
