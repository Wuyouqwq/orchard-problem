import triples.orchard_credit
import triples.orchard_augment

/- On the price-nine cover an internal pivot has only eight other
   smooth positions available on a different cubic. At an external
   pivot nine are available. Use the two actual systems in all counts. -/
namespace OrchardScale
open OrchardChains (ints)
open OrchardMesh (Z delta profiles)
open OrchardCredit (H18)
open OrchardNear (belongs)
set_option maxHeartbeats 20000000
set_option maxRecDepth 7000

/-- The sum of the two prices is integral even when their mean is not. -/
def J2 (n : Int) :=
  if n ≤ 212 then 164*(n-delta n)-1202
  else if n ≤ 215 then 165*(n-delta n)-1206
  else if n ≤ 218 then 168*(n-delta n)-1242
  else if n ≤ 221 then 170*(n-delta n)-1250
  else if n ≤ 224 then 173*(n-delta n)-1262
  else if n ≤ 230 then 175*(n-delta n)-1282
  else if n ≤ 233 then 177*(n-delta n)-1296
  else if n ≤ 236 then 179*(n-delta n)-1304
  else if n ≤ 239 then 182*(n-delta n)-1328
  else if n ≤ 242 then 183*(n-delta n)-1344
  else if n ≤ 245 then (369*(n-delta n)-2736)/2
  else if n ≤ 248 then 185*(n-delta n)-1370
  else if n ≤ 254 then (377*(n-delta n)-2768)/2
  else if n ≤ 257 then (379*(n-delta n)-2776)/2 else 191*(n-delta n)-1394
def largest (n : Int) : Int :=
  if n ≤ 215 then 131 else if n ≤ 218 then 134 else if n ≤ 221 then 136 else if n ≤ 224 then 140 else if n ≤ 227 then 141 else if n ≤ 230 then 142 else if n ≤ 233 then 144 else if n ≤ 236 then 146 else if n ≤ 242 then 149 else if n ≤ 248 then 150 else if n ≤ 251 then 154 else if n ≤ 254 then 153 else 155
def xend (n : Int) : Int := if n ≤ 251 then 42 else 40
def ratio (n : Int) : Int := if n ≤ 251 then 36 else 35
theorem rate_42 (n e Y O : Int) (hn : n ≤ 251) (he : 7*e ≤ 7*Y+12*O) :
    21*e ≤ 21*Y+ratio n*O := by unfold ratio; rw [ite_eq_left hn]; omega
theorem rate_40 (n e Y O : Int) (hn : 252 ≤ n) (he : 3*e ≤ 3*Y+5*O) :
    21*e ≤ 21*Y+ratio n*O := by unfold ratio; rw [ite_eq_right (by omega)]; omega
def W (n a : Int) := if n ≤ 227 then OrchardAugment.ranked a+120 else 9*a+(if a < 148 then 51 else 21)
def U (n a : Int) := (n-a)*(a-(n-a)+1)
def den (n a : Int) := 9*(W n a-120)
/-- Each nontriple cross pair remains in L + S at the lower sizes. -/
def crossRate (n : Int) : Int := if n ≤ 215 then 1080 else 0
def spare (n a : Int) :=
  (4*J2 n+n-delta n-4-8*a*(n-a))*W n a-1080*a*(a-1)-den n a*U n a-crossRate n*(n-delta n-4)

/-- The complementary mixed count for x ≤ 40. The positive curves other
    than the largest have size at most 49 and rate at most 23. -/
theorem mixed (t jI jO z b Y P O e : Int)
    (hi : 2*t ≤ 40*jI) (ho : 2*t ≤ 7*jO+z+b) (hb : 0 ≤ b)
    (hy : 0 ≤ Y) (hz : 0 ≤ z) (hp : 0 ≤ P) (hv : 6*z ≤ 4*(O-P))
    (he : e ≤ 6*t+Y+P-6*b-18*(jI+jO)) (hr : e ≤ 5*(jI+jO)) :
    3*e ≤ 3*Y+5*O := by omega

/-- The inputs O, v, S, g, z, L, b are totals across both systems.
    v counts missing pure directions, z cross nontriple pairs and
    g ordered nontriple partners inside the largest smooth set. -/
def Payment (n a O v : Int) : Prop :=
  let k := n-a
  ∃ S g z L b : Int, 0 ≤ O ∧ 0 ≤ v ∧ 0 ≤ g ∧ g+2*z ≤ 4*(n-delta n-4) ∧
    2*U n a+O+g ≤ S ∧ 80*a*k+45*S+360*b+36*v ≤ 40*J2 n+5*(g+z) ∧
    crossRate n*z ≤ 1080*(L+S-2*a*(a-1)) ∧ 15*L ≤ W n a*b+45*v

theorem half_paid (n a O v : Int) (ha : 128 ≤ a) (h : Payment n a O v) :
    (2*O+v)*den n a ≤ 4*spare n a := by
  obtain ⟨S,g,z,L,b,_,hv,hg,hbad,hS,hJ,hL,hM⟩ := h
  let w := W n a
  have hw : 1000 ≤ w := by unfold w W OrchardAugment.ranked; repeat' first | omega | split
  have hw' : crossRate n ≤ w := by unfold crossRate w W OrchardAugment.ranked; repeat' first | omega | split
  have h₁ := Int.mul_nonneg (show 0 ≤ w by omega)
    (show 0 ≤ 40*J2 n+5*(g+z)-(80*a*(n-a)+45*S+360*b+36*v) by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ 27*w-27000 by omega) hv
  have h₃ := Int.mul_nonneg (show 0 ≤ 90*(w-120) by omega)
    (show 0 ≤ S-2*U n a-O-g by omega)
  have h₄ := Int.mul_nonneg (show 0 ≤ 85*w-10800-5*crossRate n by omega) hg
  have h₅ := Int.mul_nonneg (show 0 ≤ 5*(w-crossRate n) by omega)
    (show 0 ≤ 4*(n-delta n-4)-g-2*z by omega)
  have eq : 5*(4*spare n a-(2*O+v)*den n a) =
      2*(w*(40*J2 n+5*(g+z)-(80*a*(n-a)+45*S+360*b+36*v))) +
      720*(W n a*b+45*v-15*L) + 10*(1080*(L+S-2*a*(a-1))-crossRate n*z) +
      ((27*w-27000)*v+90*(w-120)*(S-2*U n a-O-g) +
          (85*w-10800-5*crossRate n)*g+5*(w-crossRate n)*(4*(n-delta n-4)-g-2*z)) := by
    unfold spare den
    dsimp [w]
    grind
  omega

theorem paid (n a O v : Int) (ha : 128 ≤ a) (h : Payment n a O v) :
    (3*O+v)*den n a ≤ 6*spare n a := by
  have hp := half_paid n a O v (by omega) h
  obtain ⟨_,_,_,_,_,_,hv,_⟩ := h
  have := Int.mul_nonneg hv (show 0 ≤ den n a by unfold den W OrchardAugment.ranked; repeat' first | omega | split)
  rw [show (3*O+v)*den n a = 3*(O*den n a)+v*den n a by grind]
  rw [show (2*O+v)*den n a = 2*(O*den n a)+v*den n a by grind] at hp
  omega

def c (a : Int) : Int :=
  [7404,7422,7439,7453,7474,7491,7507,7524][(a-148).toNat]?.getD 0

def directOK (n a : Int) : Bool :=
  let p := c a
  decide (7000 ≤ p ∧ p ≤ 8000 ∧
    (10000*ratio n-21*p)*spare n a < (210000*H18 n-21*p*Z n a)*den n a) &&
    match profiles.find? (fun z => z.a == a) with
    | none => false
    | some z => z.hull.all (fun h => decide (10000*(h.2-18*h.1) ≤ p*(h.2+4*h.1)))

theorem small_rates : profiles.all (fun z => decide (49 < z.a) ||
    z.hull.all (fun h => decide (h.2 ≤ 23*h.1))) = true := by decide +kernel

theorem direct_checked : (ints 246 260).all (fun n =>
    (ints 148 (largest n)).all (directOK n)) = true := by decide +kernel

def ceiling (n : Int) : Int := if n ≤ 212 then 156 else 160

theorem cost_checked : (ints 210 260).all (fun n =>
    (ints (largest n+1) (ceiling n)).all (fun a => decide (spare n a < 0))) = true := by decide +kernel

theorem reduce_size (n a O v : Int) (hl : 210 ≤ n) (hu : n ≤ 260) (ha : ceiling n ≥ a)
    (h : largest n < a → Payment n a O v) : a ≤ largest n := by
  by_cases small : a ≤ largest n
  · exact small
  have hc := h (by omega)
  have hmin : 127 ≤ largest n := by unfold largest; repeat' first | omega | split
  have hs := paid _ _ _ _ (by omega) hc
  have hn := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cost_checked n
    (belongs hl hu)) a (belongs (by omega) ha))
  obtain ⟨_,_,_,_,_,ho,hv,_⟩ := hc
  have := Int.mul_nonneg (show 0 ≤ 3*O+v by omega) (show 0 ≤ den n a by unfold den W OrchardAugment.ranked; repeat' first | omega | split)
  omega

def Direct (n a : Int) : Prop :=
  ∃ B e e' Y O v : Int, Payment n a O v ∧ 0 ≤ Y ∧ Y ≤ v ∧
    B+Y+O ≤ 2*Z n a ∧ 2*H18 n ≤ e+e' ∧ 10000*e ≤ c a*B ∧ 21*e' ≤ 21*Y+ratio n*O

theorem direct_exclusion (n a : Int) (hl : 246 ≤ n) (hu : n ≤ 260)
    (hb : 148 ≤ a) (ha : a ≤ largest n) : ¬ Direct n a := by
  rintro ⟨B,e,e',Y,O,v,h,hy,hv,hZ,hH,he,he'⟩
  have hsp := paid _ _ _ _ (by omega) h
  have ht := List.all_eq_true.mp (List.all_eq_true.mp direct_checked n (belongs hl hu))
    a (belongs hb ha)
  obtain ⟨hp,hp',hlt⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
  let p := c a
  have hrate : 35 ≤ ratio n := by unfold ratio; split <;> omega
  have h₁ := Int.mul_nonneg (show 0 ≤ 63*p by unfold p; omega)
    (show 0 ≤ 2*Z n a-B-Y-O by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ 42*p-630000+10000*ratio n by unfold p; omega) hy
  have h₃ := Int.mul_nonneg (show 0 ≤ 10000*ratio n-21*p by unfold p; omega) (show 0 ≤ v-Y by omega)
  have eq : (10000*ratio n-21*p)*(3*O+v) - 6*(210000*H18 n-21*p*Z n a) =
      63*p*(2*Z n a-B-Y-O)+(42*p-630000+10000*ratio n)*Y+(10000*ratio n-21*p)*(v-Y)+
      63*(c a*B-10000*e)+30000*(21*Y+ratio n*O-21*e')+630000*(e+e'-2*H18 n) := by
    unfold p
    grind
  have h₄ := Int.mul_le_mul_of_nonneg_right
    (show 6*(210000*H18 n-21*p*Z n a) ≤ (10000*ratio n-21*p)*(3*O+v) by omega)
    (show 0 ≤ den n a by unfold den W OrchardAugment.ranked; repeat' first | omega | split)
  have h₅ := Int.mul_le_mul_of_nonneg_left hsp (show 0 ≤ 10000*ratio n-21*p by unfold p; omega)
  rw [Int.mul_assoc 6, Int.mul_assoc (10000*ratio n-21*p)] at h₄
  rw [show (10000*ratio n-21*p)*(6*spare n a) = 6*((10000*ratio n-21*c a)*spare n a) by unfold p; grind] at h₅
  unfold p at h₄ h₅
  omega

end OrchardScale
#print axioms OrchardScale.rate_42
#print axioms OrchardScale.rate_40
#print axioms OrchardScale.mixed
#print axioms OrchardScale.half_paid
#print axioms OrchardScale.paid
#print axioms OrchardScale.small_rates
#print axioms OrchardScale.direct_checked
#print axioms OrchardScale.reduce_size
#print axioms OrchardScale.direct_exclusion
