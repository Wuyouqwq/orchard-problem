import triples.orchard_rays

/- Two prices on the same original paths. Both tests use the
   additional neighbours required at a recognised heavy triple.
   The signed count at a primary chain can be negative. -/
namespace OrchardBridge
set_option maxHeartbeats 7000000

/-- At an internal pivot use a assigned and r recognised heavy columns,
    h demands, u spare internal partners and q for the neighbour count.
    Only the two ends can contribute a missing ray. -/
def AtI (a r h u q : Int) : Prop :=
  0 ≤ r ∧ r ≤ a ∧ 0 ≤ u ∧
  ((u=8-a ∧ h ≤ 2 ∧ h ≤ a-r ∧ 2*r-2*(1+u/2) ≤ q) ∨
   (u=7-a ∧ h ≤ a+2 ∧ h ≤ 2*a-r ∧ r-2*(1+u/2) ≤ q) ∨
   (u=6-a ∧ h ≤ 2*a ∧ -2*r ≤ q))

/-- At an exterior pivot b,c and r,w are assigned and recognised
    heavy and light columns. d counts pure exterior ends. -/
def AtO (b c r w h d q : Int) : Prop :=
  0 ≤ r ∧ r ≤ b ∧ 0 ≤ w ∧ w ≤ c ∧ 0 ≤ d ∧ d ≤ 2 ∧
  ∃ e : Int, 0 ≤ e ∧ 2 ≤ (b-r)+(c-w)+e+d ∧
   ((e=9-2*b-c ∧ 2*r+w ≤ 7+d ∧ h ≤ 2 ∧ h ≤ c-w ∧ 0 ≤ q) ∨
    (e=8-2*b-c ∧ 2*r+w ≤ 6+d ∧ h ≤ c+2 ∧ h ≤ 2*c-w ∧ -2*r ≤ q) ∨
    (e=7-2*b-c ∧ 2*r+w ≤ 5+d ∧ h ≤ 2*c ∧ -4*r ≤ q))

theorem at_i {a r h u q : Int} (ha : AtI a r h u q) :
    12*r-216+16*u+32*a ≤ 3*(2*a-h)+10*r+q ∧
    1764*r-38808+3136*u+6272*a ≤ 1119*(2*a-h)+1642*r+37*q := by
  unfold AtI at ha
  omega

theorem at_o {b c r w h d q : Int} (ho : AtO b c r w h d q) :
    12*w-216+32*(b+c) ≤ 12*c+3*(2*c-h)-20*r+9*d+q ∧
    1764*w-38808+6272*(b+c) ≤ 1988*c+1119*(2*c-h)-3284*r+2581*d+37*q := by
  obtain ⟨_,_,_,_,_,_,e,_,_,_⟩ := ho
  omega

inductive Inside : Int → Int → Int → Int → Int → Int → Prop where
  | nil : Inside 0 0 0 0 0 0
  | add {j a r h u q A R H U Q : Int} :
    AtI a r h u q → Inside j A R H U Q →
    Inside (j+1) (A+a) (R+r) (H+h) (U+u) (Q+q)

inductive Outside : Int → Int → Int → Int → Int → Int → Int → Int → Prop where
  | nil : Outside 0 0 0 0 0 0 0 0
  | add {j b c r w h d q B C R W H D Q : Int} :
    AtO b c r w h d q → Outside j B C R W H D Q →
    Outside (j+1) (B+b) (C+c) (R+r) (W+w) (H+h) (D+d) (Q+q)

theorem inside {i a r h u q : Int} (ha : Inside i a r h u q) :
    12*r-216*i+16*u+32*a ≤ 3*(2*a-h)+10*r+q ∧
    1764*r-38808*i+3136*u+6272*a ≤ 1119*(2*a-h)+1642*r+37*q := by
  induction ha with
  | nil => decide
  | add h _ _ =>
    have := at_i h
    omega

theorem outside {o b c r w h d q : Int} (ho : Outside o b c r w h d q) :
    12*w-216*o+32*(b+c) ≤ 12*c+3*(2*c-h)-20*r+9*d+q ∧
    1764*w-38808*o+6272*(b+c) ≤ 1988*c+1119*(2*c-h)-3284*r+2581*d+37*q := by
  induction ho with
  | nil => decide
  | add h _ _ =>
    have := at_o h
    omega

open OrchardNear (E bonus)
open OrchardSupport (U)
open OrchardRays (J Neighbors)
open OrchardMesh (Z)

/-- The local sums are retained before subtracting the signed bill.
    R is twice the number of recognised heavy triples. W' is twice
    the recognised light count. X is the exterior pure recognition. -/
def Paths (B l O v j Y w D f h k : Int) : Prop :=
  ∃ i a R p u q o b c r W' p' d q' X x : Int,
    Inside i a R p u q ∧ Outside o b c r W' p' d q' ∧
    R=2*r ∧ c ≤ l ∧ 0 ≤ X ∧ 2*X+3*d ≤ 2*O ∧
    Neighbors B O (p+2*(B-a)) (p'+2*(l-c)) ∧ q+q' ≤ 2*O ∧
    v ≤ x+u ∧ h ≤ w+Y+X+3*(R+W')-18*(j+i+o) ∧
    9*(j+i+o)+2*(f-D)+x+2*(B-a)+(B-2*b)+2*(l-c) ≤ k

theorem prices {B l O v j Y w D f h k : Int} (ha : Paths B l O v j Y w D f h k) :
    4*h-16*k ≤ 4*(w+Y)-216*j-16*v-32*(f-D)-48*B-14*l+14*O ∧
    1764*h-9408*k ≤
      1764*(w+Y)-116424*j-9408*v-18816*(f-D)-28224*B-6138*l+12098*O := by
  obtain ⟨i,a,R,p,u,q,o,b,c,r,W',p',d,q',X,x,hi,ho,hr,hc,hX,hO,hn,hq,hv,hh,hk⟩ := ha
  have h₁ := inside hi
  have h₂ := outside ho
  obtain ⟨_,_,_,_,_,_,_,_⟩ := hn
  omega

def f (n : Int) := n-bonus n-4
def H (n : Int) := n*(n-1)-173*f n+576
def F (n m : Int) := U n m - f n
def T (n m : Int) := (n-m)*(n-m-1)

def Ledger (n m W g j v u w Y : Int) : Prop :=
  ∃ g' z O D B l L h k : Int,
  0 ≤ g ∧ 0 ≤ g' ∧ 0 ≤ z ∧ 0 ≤ O ∧ 0 ≤ D ∧
  g+g'+2*z+2*D=2*f n ∧ 2*W=3*(g+g')+2*O+2*D ∧ L+W=Z n m ∧
  l+O+g'=T n m ∧ B+l+z=m*(n-m) ∧
  0 ≤ j ∧ 0 ≤ v ∧ 0 ≤ Y ∧ w+Y+4*j ≤ L ∧ L+2*Y ≤ u+3*v ∧
  Paths B l O v j Y w D (f n) h k ∧
  (if m < 136 then H n-4*(J n-82*D) ≤ h-4*k else 3*H n-16*(J n-82*D) ≤ 3*h-16*k)

def A (n m : Int) := 2*(H n-Z n m+4*(2*f n-J n))+24*F n m+7*T n m
def C (n m : Int) := 294*(H n-Z n m)+1568*(2*f n-J n)+4704*F n m+1023*T n m

theorem pay {n m W g j v u w Y : Int} (h : Ledger n m W g j v u w Y) :
    0 ≤ W ∧ 3*g ≤ 2*W ∧ g ≤ 2*f n ∧
    0 ≤ j ∧ 0 ≤ v ∧ 0 ≤ Y ∧ w+Y+4*j+W ≤ Z n m ∧ Z n m+2*Y ≤ u+3*v+W ∧
    (if m < 136 then A n m+2*Z n m+8*W+108*j+8*v ≤ 2*(w+Y)
     else C n m+294*Z n m+1568*W+19404*j+1568*v ≤ 294*(w+Y)) := by
  obtain ⟨g',z,O,D,B,l,L,h,k,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,hk⟩ := h
  have hb : F n m = m*(n-m)-T n m-f n := by unfold F U T; grind
  have ha := prices hp
  unfold A C
  split <;> split at hk <;> omega

#print axioms OrchardBridge.at_i
#print axioms OrchardBridge.at_o
#print axioms OrchardBridge.prices
#print axioms OrchardBridge.pay
end OrchardBridge
