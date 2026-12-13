import Std

/- The central support is at infinity.  Choose coordinates for the two
   first rows according to whether they meet on that support.
   We check the polynomial identity in both coordinate charts. -/
namespace OrchardFlanks
set_option maxHeartbeats 7000000

variable {R : Type} [Lean.Grind.CommRing R]
abbrev Vec (R : Type) := R × R × R

def cross (u v : Vec R) : Vec R :=
  (u.2.1*v.2.2-u.2.2*v.2.1, u.2.2*v.1-u.1*v.2.2, u.1*v.2.1-u.2.1*v.1)

def det (u v w : Vec R) : R :=
  u.1*(cross v w).1+u.2.1*(cross v w).2.1+u.2.2*(cross v w).2.2

def outer (q r : R → R → Vec R) (a b c d e f : R) : R :=
  det (cross (q c d) (r a b)) (cross (q d e) (r b c))
    (cross (q e f) (r c d))

def axQ (a b : R) : Vec R := (a*b, 1, -b)
def axR (a b : R) : Vec R := (a*b, 1, -a)
def parQ (a b : R) : Vec R := (1, a+b, -a)
def parR (a b : R) : Vec R := (1, a+b, -b)

theorem axes (a b c d e f : R) :
    outer axQ axR a b c d e f = outer axR axQ a b c d e f := by
  simp only [outer, det, cross, axQ, axR]
  grind

theorem parallel (a b c d e f : R) :
    outer parQ parR a b c d e f = outer parR parQ a b c d e f := by
  simp only [outer, det, cross, parQ, parR]
  grind

end OrchardFlanks
#print axioms OrchardFlanks.axes
#print axioms OrchardFlanks.parallel
