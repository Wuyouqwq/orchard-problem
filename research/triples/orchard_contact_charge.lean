import triples.orchard_contact_budget

/- Two path statistics use exactly the same system. We first prove
   the comparison for symbolic integer prices. Floating point search
   is unnecessary to replay the certificate. -/
namespace OrchardCompare
open OrchardMesh (Z)
open OrchardJoint (base P Secondary secondaryOK)
open OrchardNear (numbers belongs)
open OrchardTrade (H)
set_option maxHeartbeats 12000000

def den : Int := 100000

structure Phase where
  hi : Int
  a : Int
  b : Int
  c : Int
  g : Int
  deriving Repr

structure Row where
  m : Int
  kind : Int
  l : Int
  first : Phase
  second : Phase
  last : Int
  old : List (Int × Int)
  whole : List (Int × Int)
  deriving Repr

def late (r : Row) : Phase := ⟨0,den,0,r.last,0⟩
def missing (n : Int) (r : Row) :=
  if r.kind=4 then Z n r.m-3*(r.m/2)*(r.m/2-1) else 0
def cost (r : Row) (z : Phase) := 21*(18*den+4*z.a+72*r.l)
def credit (z : Phase) (w u : Int) := 21*((den-z.a)*w+z.b*u)
def net (r : Row) (z : Phase) (j w u : Int) := credit z w u-cost r z*j
def budget (n : Int) (r : Row) (z : Phase) :=
  21*(den*H n-r.l*P n r.m-(z.a-z.b)*Z n r.m+z.g*missing n r)-z.c*base (n-r.m)
def valid (l : Int) (z : Phase) : Bool :=
  decide (0 ≤ l ∧ 0 ≤ z.a ∧ z.a ≤ den ∧ 0 ≤ z.b ∧ 5*z.b ≤ 12*l ∧
    0 ≤ z.c ∧ z.c ≤ den ∧ 0 ≤ z.g ∧ 3*(z.b+z.g-z.a) ≤ 17*l ∧
    36*den-26*z.c ≤ 21*(z.a+9*l-z.b-z.g))

theorem sec_check : (numbers 77 97).all (fun k =>
    (numbers 0 16).all (secondaryOK k)) = true := by decide +kernel

theorem secondary {k e T : Int} (hl : 77 ≤ k) (hu : k ≤ 97) (h : Secondary k e T) :
    21*e ≤ 10*T+base k := by
  obtain ⟨t,S,ht,hb,hs,he,he'⟩ := h
  have hh := Int.mul_le_mul_of_nonneg_right (show 216 ≤ 1089-9*k by omega) ht
  have hc := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp sec_check k (belongs hl hu)) t (belongs ht (by omega)))
  omega

/-- The system has j chains, w adjusted recognitions, u contacts
    and e secondary excess. p includes its own actual payment.
    Only the sum of the two values of p has a fixed upper bound. -/
def Data (n : Int) (r : Row) (j w u e p : Int) :=
  ∃ T S F : Int, 0 ≤ j ∧ 0 ≤ T ∧ T ≤ Z n r.m ∧ 0 ≤ S ∧ 0 ≤ F ∧
    missing n r ≤ S+T ∧ w+4*j+T+S ≤ Z n r.m ∧ Z n r.m ≤ u+F+T+S ∧
    1080*j+135*T+85*S+36*F ≤ 15*p ∧ 7*e ≤ 12*T ∧ Secondary (n-r.m) e T

def score (n : Int) (r : Row) (x p : Int) :=
  den*(x-H n)+r.l*(P n r.m-p)

theorem weighted {n j w u e p : Int} {r : Row} {z : Phase}
    (hl : 77 ≤ n-r.m) (hu : n-r.m ≤ 97) (hd : Data n r j w u e p)
    (hz : valid r.l z = true) (h : net r z j w u < budget n r z) :
    score n r (w-18*j+e) p < 0 := by
  obtain ⟨T,S,F,_,hT,_,hS,hF,hmiss,hw,hk,hp,he,he'⟩ := hd
  have hs := secondary hl hu he'
  obtain ⟨h₀,h₁,_,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := of_decide_eq_true hz
  have e₁ := Int.mul_nonneg (show 0 ≤ den-z.c by omega) (show 0 ≤ 12*T-7*e by omega)
  have e₂ := Int.mul_nonneg h₄ (show 0 ≤ 10*T+base (n-r.m)-21*e by omega)
  have v₁ := Int.mul_nonneg h₁ (show 0 ≤ Z n r.m-w-4*j-T-S by omega)
  have v₂ := Int.mul_nonneg h₂ (show 0 ≤ u+F+T+S-Z n r.m by omega)
  have v₃ := Int.mul_nonneg h₆ (show 0 ≤ S+T-missing n r by omega)
  have v₄ := Int.mul_nonneg h₀ (show 0 ≤ 15*p-1080*j-135*T-85*S-36*F by omega)
  have v₅ := Int.mul_nonneg (show 0 ≤ 12*r.l-5*z.b by omega) hF
  have v₆ := Int.mul_nonneg (show 0 ≤ 17*r.l-3*(z.b+z.g-z.a) by omega) hS
  have v₇ := Int.mul_nonneg (show 0 ≤ 21*(z.a+9*r.l-z.b-z.g)-(36*den-26*z.c) by omega) hT
  have identity : 5*(net r z j w u-budget n r z)-105*score n r (w-18*j+e) p =
      15*((den-z.c)*(12*T-7*e))+5*(z.c*(10*T+base (n-r.m)-21*e))+
      105*(z.a*(Z n r.m-w-4*j-T-S))+105*(z.b*(u+F+T+S-Z n r.m))+
      105*(z.g*(S+T-missing n r))+7*(r.l*(15*p-1080*j-135*T-85*S-36*F))+
      21*((12*r.l-5*z.b)*F)+35*((17*r.l-3*(z.b+z.g-z.a))*S)+
      5*((21*(z.a+9*r.l-z.b-z.g)-(36*den-26*z.c))*T) := by
    unfold net credit cost budget score
    grind
  omega

def zeroOK (n : Int) (r : Row) : Bool :=
  decide (0 ≤ r.l ∧ den*base (n-r.m)+max 0 ((10*den-189*r.l)*Z n r.m) <
      21*(den*H n-r.l*P n r.m))

theorem inactive {n e p T : Int} {r : Row} (hl : 77 ≤ n-r.m) (hu : n-r.m ≤ 97)
    (ho : zeroOK n r = true) (hT : 0 ≤ T) (hk : T ≤ Z n r.m) (hp : 9*T ≤ p)
    (he : Secondary (n-r.m) e T) : score n r e p < 0 := by
  obtain ⟨hr,hb⟩ := of_decide_eq_true ho
  have hs := secondary hl hu he
  have a := Int.mul_nonneg hr (show 0 ≤ p-9*T by omega)
  have b := Int.mul_nonneg (show 0 ≤ den by unfold den; omega)
    (show 0 ≤ 10*T+base (n-r.m)-21*e by omega)
  have z : (10*den-189*r.l)*T ≤ max 0 ((10*den-189*r.l)*Z n r.m) := by
    rcases Int.le_total (10*den-189*r.l) 0 with hx|hx
    · have := Int.mul_nonpos_of_nonpos_of_nonneg hx hT
      omega
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hk hx) (by omega)
  have iden : 21*score n r e p+21*(r.l*(p-9*T))+den*(10*T+base (n-r.m)-21*e) =
      den*base (n-r.m)+(10*den-189*r.l)*T-21*(den*H n-r.l*P n r.m) := by
    unfold score
    grind
  omega

end OrchardCompare
#print axioms OrchardCompare.secondary
#print axioms OrchardCompare.weighted
#print axioms OrchardCompare.inactive
