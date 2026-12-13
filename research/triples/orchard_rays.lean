import triples.orchard_contact_budget

/- Local payments at a mixed column. Use fortieths of the cover price.
   On an exterior support, a heavy column has two internal partners.
   A light column has one. A demand is an internal first row or a ray
   not used by the path at the other pivot. -/
namespace OrchardRays
open OrchardNear (E bonus)
open OrchardSupport (U)
open OrchardMesh (Z)
set_option maxHeartbeats 12000000

/-- Capacities on t chosen columns when f of the two first rows are
    internal. Only an assigned end can lose a ray. -/
def Demand (f t h : Int) : Prop :=
  (f=0 ∧ h ≤ 2 ∧ h ≤ t) ∨
  (f=1 ∧ h ≤ t+2 ∧ h ≤ 2*t) ∨ (f=2 ∧ h ≤ 2*t)

/-- At an internal pivot, a heavy column uses one internal position.
    Missing directions on pure triples use r more. -/
def Inside (t h a : Int) : Prop :=
  (∃ f r : Int, 0 ≤ t ∧ 0 ≤ r ∧ t+r+f ≤ 8 ∧ Demand f t h ∧
    360 ≤ a+45*t+36*r) ∨
  (t=1 ∧ h ≤ 2 ∧ 35 ≤ a) ∨ (t=0 ∧ h=0 ∧ 0 ≤ a)

/-- s counts covered internal partners at an exterior pivot. l of the
    assigned columns have one internal and one external partner. -/
def Outside (s l h a : Int) : Prop :=
  (∃ f : Int, 0 ≤ l ∧ l ≤ s ∧ s+f ≤ 9 ∧ Demand f l h ∧ 360 ≤ a+40*s) ∨
  (s=1 ∧ l=1 ∧ h ≤ 2 ∧ 40 ≤ a) ∨ (l=0 ∧ h=0 ∧ 0 ≤ s ∧ 0 ≤ a)

theorem inside {t h a : Int} (hs : Inside t h a) :
    12*h ≤ a+9*t ∧ 180*h ≤ 29*a+45*t := by
  rcases hs with ⟨f,r,_,_,_,hd,_⟩|hu|hv
  · unfold Demand at hd
    omega
  · omega
  · omega

theorem outside {s l h a : Int} (hs : Outside s l h a) :
    84*h ≤ 7*a+88*l ∧ 180*h ≤ 37*a+40*s := by
  rcases hs with ⟨f,_,_,_,hd,_⟩|hu|hv
  · unfold Demand at hd
    omega
  · omega
  · omega

inductive Internal : Int → Int → Int → Prop where
  | nil : Internal 0 0 0
  | add {t h a u k b : Int} :
      Inside t h a → Internal u k b → Internal (t+u) (h+k) (a+b)

inductive External : Int → Int → Int → Int → Prop where
  | nil : External 0 0 0 0
  | add {s l h a v t k b : Int} : Outside s l h a → External v t k b →
      External (s+v) (l+t) (h+k) (a+b)

theorem sum_in {t h a : Int} (hs : Internal t h a) :
    12*h ≤ a+9*t ∧ 180*h ≤ 29*a+45*t := by
  induction hs with
  | nil => decide
  | add item _ _ => have := inside item; omega

theorem sum_out {s l h a : Int} (hs : External s l h a) :
    84*h ≤ 7*a+88*l ∧ 180*h ≤ 37*a+40*s := by
  induction hs with
  | nil => decide
  | add item _ _ => have := outside item; omega

/-- Each occurrence of a heavy column on an exterior pencil faces
    another heavy column or an exceptional vertex (x), a light column
    (y), or a pure exterior triple (z). The pure triples have O sides. -/
def Neighbors (B O p q : Int) : Prop :=
  ∃ x y z : Int, 0 ≤ x ∧ B=x+y+z ∧ z ≤ O ∧ 2*x+y ≤ p ∧ y ≤ q

def J (n : Int) := 82*(n-bonus n)-601
def P (n m : Int) := 8*J n+n-bonus n-4-8*(m*(n-m))-9*U n m
def gain (n m : Int) : Int :=
  let a := U n m-(n-bonus n-4)
  let d := (n-m)*(n-m-1)
  max (150*a-126*d) (84*a-11*d)

theorem toll {n m B l O a b p q : Int} (hx : Internal B p a)
    (hy : External (B+l) l q b) (hn : Neighbors B O p q)
    (ho : 0 ≤ O) (_ha : 0 ≤ U n m-(n-bonus n-4)) (hd : 0 ≤ (n-m)*(n-m-1))
    (hb : U n m-(n-bonus n-4)+O ≤ B)
    (hl : l+O ≤ (n-m)*(n-m-1)) : gain n m ≤ 10*(a+b)+25*O := by
  have := sum_in hx
  have := sum_out hy
  obtain ⟨x,y,z,_,_,_,_,_⟩ := hn
  simp only [gain]
  omega

/-- Geometry supplies a cover in the cheaper of the two systems,
    with the heavy and light mixed directions and the actual path bills.
    Uncovered partners on defective lines are counted at unit cost. -/
def Ledger (n m W g j v L u : Int) : Prop :=
  ∃ g' z O D B l p q a b t Y : Int, 0 ≤ g ∧ 0 ≤ g' ∧ 0 ≤ z ∧ 0 ≤ O ∧ 0 ≤ D ∧
    g+g'+2*z+2*D=E n ∧ 2*W=3*(g+g')+2*O+2*D ∧ L+W=Z n m ∧
    l+O+g'=(n-m)*(n-m-1) ∧ B+l+z=m*(n-m) ∧
    0 ≤ j ∧ 0 ≤ v ∧ OrchardContact.Tally L u t v Y ∧
    Internal B p a ∧ External (B+l) l q b ∧ Neighbors B O p q ∧
    40*(m*(n-m)+g+z+9*j)+45*B+36*v+a+b ≤ 40*(J n-82*D)

def cash (n m t : Int) : Int :=
  150*P n m-3*gain n m-max (850*t) (1275*t-1275*(E n/2))

theorem payment {n m W g j v L u t : Int} (h : Ledger n m W g j v L u)
    (hm : 125 ≤ m) (hk : 1 ≤ n-m) (hn : n ≤ 203) (ht : t ≤ W) :
    0 ≤ j ∧ 0 ≤ v ∧ Z n m ≤ W+u+3*v ∧
    10800*j+1080*v+850*(W-t) ≤ cash n m t := by
  obtain ⟨g',z,O,D,B,l,p,q,a,b,r,Y,hg,hg',hz,hO,hD,he,hW,hL,hl,hB,hj,hv,hc,
    hx,hy,had,hbill⟩ := h
  have hw := OrchardContact.whole hc
  obtain ⟨_,_,_,_,_⟩ := hc.counts
  have hid : U n m = m*(n-m)-(n-m)*(n-m-1) := by unfold U; grind
  have hi : 0 ≤ U n m-(n-bonus n-4) := by
    have := Int.mul_nonneg (show 0 ≤ n-m-1 by omega) (show 0 ≤ m-(n-m)-1 by omega)
    have h' : U n m = (n-m-1)*(m-(n-m)-1)+n-1 := by unfold U; grind
    unfold bonus
    split <;> omega
  have hd := Int.mul_nonneg (show 0 ≤ n-m by omega) (show 0 ≤ n-m-1 by omega)
  have he' : E n = 2*(n-bonus n-4) := by unfold E; omega
  have hl' := toll hx hy had hO hi hd (by omega) (by omega)
  unfold cash P
  omega

end OrchardRays
#print axioms OrchardRays.toll
#print axioms OrchardRays.payment
