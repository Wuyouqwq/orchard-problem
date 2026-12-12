import Std

namespace OrchardRing
open Lean.Grind
variable {K : Type} [CommRing K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
set_option maxHeartbeats 3000000

/-- The first of the two positive terms in the corner equation. -/
theorem larger {u b g X : K} (hu : 0 < u) (hb : 0 < b) (hg : 0 < g)
    (hx : X*g = u*(g+b)) : u < X := by
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_le_mul_of_nonneg_right (show X ≤ u by grind) (show 0 ≤ g by grind)
  have := OrderedRing.mul_pos hu hb
  grind

/-- Orient the corner so that the outgoing difference is positive.
    This works in either orientation of the square. -/
theorem rise {a b g u v X Y l p : K} (hb : 0 < b) (hg : 0 < g)
    (hx : X*g = u*(g+b)) (hy : v < Y)
    (hp : 0 < p) (hl : l*g < a) (hq : a*p < b*(1-Y))
    (he : X+Y = 1+l*p) : u+v < 1 := by
  have h₁ := OrderedRing.mul_lt_mul_of_pos_right hl hp
  have h₂ := congrArg (fun z => z*g) he
  apply Classical.byContradiction
  intro h
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right (show 1-Y ≤ u by grind)
    (show 0 ≤ g+b by grind)
  grind

structure Corner (R : Type) where
  a : R
  b : R
  u : R
  v : R
  p : R
  X : R
  Y : R

structure Valid (z : Corner K) : Prop where
  ha : 0 < z.a
  hb : 0 < z.b
  hu : 0 < z.u
  hv : 0 < z.v

/-- Local coordinates after clearing all positive denominators. -/
structure Star (w z t : Corner K) : Prop where
  pos : Valid z
  right : z.v+t.u = 1
  diff : z.p = t.a-z.b
  x : z.X*(1+w.a) = z.u*(1+w.a+z.b)
  y : z.Y*(1+t.b) = z.v*(1+t.b+z.a)
  incidence : z.X+z.Y = 1+w.p*z.p
  before : -z.b*w.p < z.a*(1-z.X)
  after : z.a*z.p < z.b*(1-z.Y)

theorem increases {r w z t : Corner K}
    (hw : Star r w z) (hz : Star w z t) (ht : Star z t r) : z.u < t.u := by
  have ha := hz.pos.ha
  have hb := hz.pos.hb
  have hw' := hw.pos.ha
  have ht' := ht.pos.hb
  have h₀ := hz.right
  have h₁ := hz.incidence
  have hx := larger hz.pos.hu hb (by grind) hz.x
  have hy := larger hz.pos.hv ha (by grind) hz.y
  by_cases hp : 0 < z.p
  · have hl := hw.after
    have hd := hw.diff
    have hpos := OrderedRing.mul_pos hw.pos.hb
      (show 0 < w.Y from Std.lt_trans hw.pos.hv (larger hw.pos.hv hw' (by grind) hw.y))
    have hm : w.p*(1+w.a) < z.a := by grind
    have := rise hb (by grind) hz.x hy hp hm hz.after h₁
    grind
  by_cases hl : w.p < 0
  · have hk := ht.before
    have hd := hz.diff
    have hpos := OrderedRing.mul_pos ht.pos.ha
      (show 0 < t.X from Std.lt_trans ht.pos.hu (larger ht.pos.hu ht' (by grind) ht.x))
    have hm : (-z.p)*(1+t.b) < z.b := by grind
    have := rise ha (by grind) hz.y hx (show 0 < -w.p by grind) hm
      (show z.b*(-w.p) < z.a*(1-z.X) by have := hz.before; grind)
      (show z.Y+z.X = 1+(-z.p)*(-w.p) by grind)
    grind
  have := OrderedRing.mul_nonneg (show 0 ≤ w.p by grind) (show 0 ≤ -z.p by grind)
  grind

theorem four_impossible (w x y z : Corner K)
    (a : Star z w x) (b : Star w x y) (c : Star x y z) (d : Star y z w) : False := by
  have h₁ := increases a b c
  have h₂ := increases b c d
  have h₃ := increases c d a
  have h₄ := increases d a b
  grind

end OrchardRing
#print axioms OrchardRing.four_impossible
