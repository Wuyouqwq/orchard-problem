import Std

/- Geometry supplies shifted columns on a fixed integral cubic. This
   module works in its abstract additive group, allowing torsion.
   No assertion about coincident cubics follows from a contact. -/
namespace OrchardContact
variable {G : Type} [Lean.Grind.IntModule G]

def Same (a b : G) : Prop := a = b ∨ a = -b

/-- The first row in the triangular sector on a chosen inward ray
    yields the shifted partner by subtracting two line sums. -/
theorem shift {p q r t z κ : G}
    (center : p+q+r=κ) (side : t+q+z=κ) :
    z = r+(p-t) := by grind

/-- Choose an inward ray at each pivot. Rotate and reflect the cyclic
    star until the two chosen rays are at distance one or two.
    At distance one the opposite side of the sector is shared.
    At distance two the two sides meet on the intervening ray. -/
inductive Contact (p q r a b : G) : Prop where
  | adjacent (z : G) (h : z = r+a) (k : z = r+b)
  | separated (x y : G) (h : x = q+a) (k : y = p+b)
      (meet : x+y+r = p+q+r)

theorem agree {p q r a b : G} (h : Contact p q r a b) :
    Same a b := by
  cases h with
  | adjacent => left; grind
  | separated => right; grind

theorem unsigned {p q r a b u v : G} (h : Contact p q r a b)
    (f : Same u a) (g : Same v b) : Same u v := by
  have k := agree h
  unfold Same at *
  grind

/-- Separate the four multiplicities of available pivot assignments.
    The two directions at a missing pivot are paid together.
    All foreign recognitions contribute to the zero-assignment part. -/
structure Tally (L u pairs missing foreign : Int) : Prop where
  counts : ∃ a b c d : Int, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
    L = 6*(a+b+c+d) ∧ u = 6*d ∧ pairs = 2*c+6*d ∧
    missing = 6*a+4*b+2*c ∧ 0 ≤ foreign ∧ foreign ≤ 6*a

variable {L u pairs v Y : Int}

theorem whole (t : Tally L u pairs v Y) : L+2*Y ≤ u+3*v := by
  obtain ⟨_,_,_,_,_⟩ := t.counts
  omega

theorem both (t : Tally L u pairs v Y) : L+Y ≤ pairs+2*v := by
  obtain ⟨_,_,_,_,_⟩ := t.counts
  omega

/-- K is the defect-corrected internal total before deducting the
    same-side defects R, exterior triples O, and defect slack D.
    P is the available cover budget on the same scale as 8J.
    For an individual system use its actual J in P. -/
theorem support {K R O D b P : Int}
    (t : Tally L u pairs v Y)
    (count : 2*L+3*R+2*O+2*D=2*K)
    (bill : 720*b+72*v+18*Y+90*O+85*R+6570*D ≤ 10*P) :
    24*K + 66*(O+Y) + 49*R + 6546*D + 720*b ≤ 24*u + 10*P := by
  have := whole t
  omega

theorem mutual_support {K R O D b P : Int}
    (t : Tally L u pairs v Y)
    (count : 2*L+3*R+2*O+2*D=2*K)
    (bill : 720*b+72*v+18*Y+90*O+85*R+6570*D ≤ 10*P) :
    36*K + 54*(O+Y) + 31*R + 6534*D + 720*b ≤ 36*pairs + 10*P := by
  have := both t
  omega

end OrchardContact

#print axioms OrchardContact.shift
#print axioms OrchardContact.unsigned
#print axioms OrchardContact.whole
#print axioms OrchardContact.both
#print axioms OrchardContact.support
#print axioms OrchardContact.mutual_support
