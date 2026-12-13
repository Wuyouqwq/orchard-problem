import triples.orchard_near_proof
import triples.orchard_sparse

/- Restore all holes at once. Melchior's inequality on the augmented
   real configuration turns a triple through a hole into a debit.
   Geometry is represented by explicit counting inequalities. -/
namespace OrchardAugment
open OrchardNear (numbers belongs J8 E price_clear)
open OrchardLosses (Small covers_small)
set_option maxHeartbeats 32000000
set_option maxRecDepth 18000

def margin (u l r : Int) : Int :=
  u*l-l*l-9*u-3*l+13+r*(2*u-2*r-3*l-3)

/-- y counts new triples in the original set before filling holes.
    q of these use a chord through a hole. t is the ordinary line count
    after filling the holes. N = u+r. Counts are doubled to avoid floors. -/
theorem augmented (u l r y q t z f D b n ans : Int)
    (hn : n = u+l) (hB : 6*b ≤ u*u-D-3*z+2*f) (hD : r*(u-r) ≤ D)
    (hf : 0 ≤ f) (hz : f ≤ z) (ha : ans ≤ b+y)
    (hnew : 2*y ≤ 2*q+2*(z-f)+l*(l-1))
    (hcharged : 2*t+6*y ≤ 2*(u+r)*(1+l)+l*(l-1))
    (hmel : 3+q ≤ t) :
    margin u l r ≤ 2*(n*(n-3)+2-6*ans) := by
  subst n
  rw [Int.mul_assoc 2 (u+r)] at hcharged
  have eq : 2*((u+l)*(u+l-3)+2-6*ans)-margin u l r =
      12*(b+y-ans)+2*(u*u-D-3*z+2*f-6*b)+2*(D-r*(u-r))+
      3*z-f+3*(t-q-3)+3*((u+r)*(1+l)-t-3*y+q+z-f-y+l*(l-1)) := by
    unfold margin
    grind
  omega

def ranked (a : Int) := (414*a-3675+49)/50

def W (n m : Int) : Int :=
  if n ≤ 227 ∧ m ≤ 185 then (414*m-3675+49)/50+120
  else if m ≤ 165 then 9*m+51 else if m ≤ 220 then 9*m+21 else 10*m+120
def price8 (n : Int) : Int :=
  if n ≤ 248 then
    if n ≤ 212 then (658*(n-OrchardNear.bonus n)-4808)/9
    else if n ≤ 215 then (662*(n-OrchardNear.bonus n)-4824)/9
    else if n ≤ 218 then (674*(n-OrchardNear.bonus n)-4968)/9
    else if n ≤ 221 then (682*(n-OrchardNear.bonus n)-5000)/9
    else if n ≤ 224 then (694*(n-OrchardNear.bonus n)-5048)/9
    else if n ≤ 230 then (702*(n-OrchardNear.bonus n)-5128)/9
    else if n ≤ 233 then (710*(n-OrchardNear.bonus n)-5184)/9
    else if n ≤ 236 then (718*(n-OrchardNear.bonus n)-5216)/9
    else if n ≤ 239 then (730*(n-OrchardNear.bonus n)-5312)/9
    else if n ≤ 242 then (734*(n-OrchardNear.bonus n)-5376)/9
    else if n ≤ 245 then (740*(n-OrchardNear.bonus n)-5472)/9
    else (742*(n-OrchardNear.bonus n)-5480)/9
  else if n ≤ 254 then 84*(n-OrchardNear.bonus n)-616
  else if n ≤ 260 then (766*(n-OrchardNear.bonus n)-5576)/9
  else if n ≤ 263 then 86*(n-OrchardNear.bonus n)-626 else J8 n

/-- The price-nine cover pays 9/8 per covered mixed direction at
    internal pivots. Only nontriple directions lose the eighth. -/
theorem scaled_price (n m k S b v g w J : Int) (hl : 255 ≤ n) (hu : n ≤ 260)
    (hprice : 2*J ≤ 191*(n-OrchardNear.bonus n)-1394)
    (hnon : g+2*w ≤ E n) (hw : 0 ≤ w)
    (hcover : 40*m*k+45*S+360*b+36*v ≤ 40*J+5*(g+w)) :
    40*m*k+45*S+360*b+36*v ≤ 45*price8 n := by
  unfold price8
  rw [ite_eq_right (show ¬ n ≤ 248 by omega), ite_eq_right (show ¬ n ≤ 254 by omega), ite_eq_left hu]
  unfold E at hnon
  omega

theorem paired_price (n m k S b v g w J : Int) (hu : n ≤ 248)
    (hprice : 4*J ≤ if n ≤ 212 then 328*(n-OrchardNear.bonus n)-2404
      else if n ≤ 215 then 330*(n-OrchardNear.bonus n)-2412
      else if n ≤ 218 then 336*(n-OrchardNear.bonus n)-2484
      else if n ≤ 221 then 340*(n-OrchardNear.bonus n)-2500
      else if n ≤ 224 then 346*(n-OrchardNear.bonus n)-2524
      else if n ≤ 230 then 350*(n-OrchardNear.bonus n)-2564
      else if n ≤ 233 then 354*(n-OrchardNear.bonus n)-2592
      else if n ≤ 236 then 358*(n-OrchardNear.bonus n)-2608
      else if n ≤ 239 then 364*(n-OrchardNear.bonus n)-2656
      else if n ≤ 242 then 366*(n-OrchardNear.bonus n)-2688
      else if n ≤ 245 then 369*(n-OrchardNear.bonus n)-2736
      else 370*(n-OrchardNear.bonus n)-2740)
    (hnon : g+2*w ≤ E n) (hw : 0 ≤ w)
    (hcover : 40*m*k+45*S+360*b+36*v ≤ 40*J+5*(g+w)) :
    40*m*k+45*S+360*b+36*v ≤ 45*price8 n := by
  unfold price8
  rw [ite_eq_left hu]
  unfold E at hnon
  repeat' first | omega | split | split at hprice

theorem first_price (n m k S b v g w J : Int) (hl : 249 ≤ n) (hu : n ≤ 254)
    (hprice : 4*J ≤ 377*(n-OrchardNear.bonus n)-2768)
    (hnon : g+2*w ≤ E n) (hw : 0 ≤ w)
    (hcover : 40*m*k+45*S+360*b+36*v ≤ 40*J+5*(g+w)) :
    40*m*k+45*S+360*b+36*v ≤ 45*price8 n := by
  unfold price8
  rw [ite_eq_right (by omega), ite_eq_left hu]
  unfold E at hnon
  omega

def minimum (n k : Int) := max 0 (k*(n-k-k+1))

/-- Keep the dependence on the internal nontriple count until the
    last elimination. The factor 17 comes from 9 minus one half. -/
def available (n k : Int) :=
  2*(if n ≤ 248 then
       if n ≤ 212 then 657*(n-OrchardNear.bonus n)-4812
       else if n ≤ 215 then 661*(n-OrchardNear.bonus n)-4828
       else if n ≤ 218 then 673*(n-OrchardNear.bonus n)-4972
       else if n ≤ 221 then 681*(n-OrchardNear.bonus n)-5004
       else if n ≤ 224 then 693*(n-OrchardNear.bonus n)-5052
       else if n ≤ 230 then 701*(n-OrchardNear.bonus n)-5132
       else if n ≤ 233 then 709*(n-OrchardNear.bonus n)-5188
       else if n ≤ 236 then 717*(n-OrchardNear.bonus n)-5220
       else if n ≤ 239 then 729*(n-OrchardNear.bonus n)-5316
       else if n ≤ 242 then 733*(n-OrchardNear.bonus n)-5380
       else if n ≤ 245 then 739*(n-OrchardNear.bonus n)-5476
       else 741*(n-OrchardNear.bonus n)-5484
     else if n ≤ 254 then 755*(n-OrchardNear.bonus n)-5540
     else 759*(n-OrchardNear.bonus n)-5556)-minimum n k

def charge (n k S b v : Int) : Prop :=
  if (255 ≤ n ∨ 55 ≤ k) ∧ n ≤ 257 then 80*(n-k)*k+85*S+720*b+72*v ≤ 5*available n k
  else 40*(n-k)*k+45*S+360*b+36*v ≤ 45*price8 n

theorem internal_price (n k S b v g w J : Int) (hl : 255 ≤ n) (hu : n ≤ 257)
    (hprice : 4*J ≤ 379*(n-OrchardNear.bonus n)-2776)
    (hbad : g+2*w ≤ E n) (hS : minimum n k+g ≤ S)
    (hcover : 40*(n-k)*k+45*S+360*b+36*v ≤ 40*J+5*(g+w)) :
    charge n k S b v := by
  unfold charge available
  rw [ite_eq_left (And.intro (Or.inl hl) hu), ite_eq_right (show ¬n ≤ 248 by omega), ite_eq_right (show ¬n ≤ 254 by omega)]
  unfold E at hbad
  rw [Int.mul_assoc 40 (n-k) k] at hcover
  rw [Int.mul_assoc 80 (n-k) k]
  omega

theorem paired_internal (n k S b v g w J : Int) (hk : 55 ≤ k) (hu : n ≤ 248)
    (hprice : 4*J ≤ if n ≤ 212 then 328*(n-OrchardNear.bonus n)-2404
      else if n ≤ 215 then 330*(n-OrchardNear.bonus n)-2412
      else if n ≤ 218 then 336*(n-OrchardNear.bonus n)-2484
      else if n ≤ 221 then 340*(n-OrchardNear.bonus n)-2500
      else if n ≤ 224 then 346*(n-OrchardNear.bonus n)-2524
      else if n ≤ 230 then 350*(n-OrchardNear.bonus n)-2564
      else if n ≤ 233 then 354*(n-OrchardNear.bonus n)-2592
      else if n ≤ 236 then 358*(n-OrchardNear.bonus n)-2608
      else if n ≤ 239 then 364*(n-OrchardNear.bonus n)-2656
      else if n ≤ 242 then 366*(n-OrchardNear.bonus n)-2688
      else if n ≤ 245 then 369*(n-OrchardNear.bonus n)-2736
      else 370*(n-OrchardNear.bonus n)-2740)
    (hbad : g+2*w ≤ E n) (hS : minimum n k+g ≤ S)
    (hcover : 40*(n-k)*k+45*S+360*b+36*v ≤ 40*J+5*(g+w)) :
    charge n k S b v := by
  unfold charge available
  rw [ite_eq_left (And.intro (Or.inr hk) (show n ≤ 257 by omega)), ite_eq_left hu]
  unfold E at hbad
  rw [Int.mul_assoc 40 (n-k) k] at hcover
  rw [Int.mul_assoc 80 (n-k) k]
  repeat' first | omega | split | split at hprice

theorem sparse_price (n k S b v g w J : Int) (hk : 55 ≤ k) (hl : 249 ≤ n) (hu : n ≤ 254)
    (hprice : 4*J ≤ 377*(n-OrchardNear.bonus n)-2768)
    (hbad : g+2*w ≤ E n) (hS : minimum n k+g ≤ S)
    (hcover : 40*(n-k)*k+45*S+360*b+36*v ≤ 40*J+5*(g+w)) :
    charge n k S b v := by
  unfold charge available
  rw [ite_eq_left (And.intro (Or.inr hk) (show n ≤ 257 by omega)), ite_eq_right (by omega), ite_eq_left hu]
  unfold E at hbad
  rw [Int.mul_assoc 40 (n-k) k] at hcover
  rw [Int.mul_assoc 80 (n-k) k]
  omega

def bound (n k : Int) : Int :=
  let m := n-k
  if (255 ≤ n ∨ 55 ≤ k) ∧ n ≤ 257 then ((available n k-16*m*k)*W n m-2160*m*(m-1))/(17*W n m-2160)
  else ((9*price8 n-8*m*k)*W n m-1080*m*(m-1))/(9*(W n m-120))

theorem eliminate (n k S b v L : Int) (hw : 450 ≤ W n (n-k)) (hv : 0 ≤ v)
    (hJ : charge n k S b v) (hL : (n-k)*(n-k-1) ≤ L+S)
    (hM : 15*L ≤ W n (n-k)*b+45*v) : S ≤ bound n k := by
  unfold charge at hJ
  unfold bound
  dsimp only
  split at hJ
  · rw [ite_eq_left (by assumption)]
    let m := n-k
    let w := W n (n-k)
    apply (Int.le_ediv_iff_mul_le (show 0 < 17*w-2160 by unfold w; omega)).2
    have ha := Int.mul_nonneg (show 0 ≤ w by unfold w; omega)
      (show 0 ≤ 5*available n k-(80*m*k+85*S+720*b+72*v) by unfold m; omega)
    have hb := Int.mul_nonneg (show 0 ≤ 72*w-32400 by unfold w; omega) hv
    have he : 5*((available n k-16*m*k)*w-2160*m*(m-1)-S*(17*w-2160)) =
        w*(5*available n k-(80*m*k+85*S+720*b+72*v)) + 720*(w*b+45*v-15*L) +
        (72*w-32400)*v + 10800*(L+S-m*(m-1)) := by grind
    unfold m w at *
    omega
  · rw [ite_eq_right (by assumption)]
    exact price_clear _ _ _ _ _ _ _ _ hw hv hJ hL hM

def omitted (n k : Int) := min (E n) (bound n k-minimum n k)
def cap (n k : Int) := n-k+min (bound n k) ((n-k)*k+E n)
def M (n k : Int) :=
  (if n ≤ 252 then 128 else if n ≤ 254 then 129 else if n ≤ 255 then 130 else if n ≤ 257 then 131 else if n ≤ 260 then 132 else 133) - k
def omittedTail (n : Int) := if n ≤ 254 then 7 else 8
def rad (n k : Int) := (n-k-5)*M n k / (n-k-5-M n k)
def base (m k : Int) := m*k-k*k-9*m-3*k+13

def scan (n k : Int) : Bool :=
  let m := n-k
  let v := rad n k
  let d := cap n k
  let e := omitted n k
  decide (191 ≤ m ∧ 44 ≤ k ∧ k ≤ 64 ∧ 4*k+4 ≤ n ∧ d < (m-5)*(m-10) ∧
      0 ≤ e ∧ e < 6*(m-omittedTail n-d/m-k-1) ∧ 0 < v ∧ 0 < base m k ∧
      0 < base m k+v*(2*m-3*k-28-2*v) ∧
      0 ≤ M n k ∧ 2*M n k < m-omittedTail n) &&
    (numbers (M n k+1) (m-omittedTail n-1)).all
      (fun x => decide (d < x*(m-x) ∨ e < (x-2*k-2)*(m-x)) ||
        (decide (n ≤ 254) && OrchardSparse.test n k x))

def test (n k : Int) : Bool :=
  let m := n-k
  decide (204 ≤ m ∧ 1 ≤ k ∧ 64*(k+4) ≤ 15*(m-4)) ||
    decide (bound n k < minimum n k) || scan n k

theorem checked : (numbers 252 266).all (fun n =>
    (numbers 4 (n-161)).all (test n)) = true := by decide +kernel

structure Cover (n k d g : Int) : Prop where
  count : ∃ S b v L : Int, minimum n k+g ≤ S ∧ 0 ≤ g ∧ g ≤ E n ∧
    S ≤ (n-k)*k+E n ∧ 0 ≤ v ∧ charge n k S b v ∧
    (n-k)*(n-k-1) ≤ L+S ∧ 15*L ≤ W n (n-k)*b+45*v ∧ d ≤ n-k+S

theorem classify (n k d g : Int) (hl : 252 ≤ n) (hu : n ≤ 266)
    (hk : 1 ≤ k) (hm : 161 ≤ n-k) (h : 4 ≤ k → Cover n k d g) :
    Small (n-k) k ∨ (scan n k = true ∧ d ≤ cap n k ∧ g ≤ omitted n k) := by
  by_cases small : k ≤ 3
  · exact Or.inl (covers_small n k (Or.inl ⟨by omega,small⟩) hk)
  obtain ⟨S,b,v,L,hlo,hg,he,hhi,hv,hJ,hL,hM,hD⟩ := (h (by omega)).count
  have hw : 450 ≤ W n (n-k) := by
    unfold W
    repeat' first | omega | split
  have hb : S ≤ bound n k := eliminate _ _ _ _ _ _ hw hv hJ hL hM
  have ht := List.all_eq_true.mp (List.all_eq_true.mp checked n (belongs hl hu))
    k (belongs (by omega) (by omega))
  unfold test at ht
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
  rcases ht with (yes|no)|good
  · exact Or.inl (by unfold Small; omega)
  · omega
  · unfold cap omitted
    exact Or.inr ⟨good,by omega,by omega⟩

theorem gap (n k x : Int) (ht : scan n k = true)
    (hd : x*(n-k-x) ≤ cap n k)
    (he : (x-2*k-2)*(n-k-x) ≤ omitted n k)
    (hs : n ≤ 254 → 191 ≤ n-k → n-k ≤ 195 → 64 ≤ n-k-x → n-k-x ≤ 71 →
      OrchardSparse.Account n k x) :
    x ≤ M n k ∨ n-k-omittedTail n ≤ x := by
  apply Classical.byContradiction
  intro hh
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).2 x
    (belongs (by omega) (by omega))
  rcases Bool.or_eq_true_iff.mp h with g|g
  · have := of_decide_eq_true g
    omega
  obtain ⟨hn,hq⟩ := Bool.and_eq_true_iff.mp g
  apply OrchardSparse.exclude _ _ _ hq
  unfold OrchardSparse.test at hq
  dsimp only at hq
  have := of_decide_eq_true hq
  exact hs (of_decide_eq_true hn) (by omega) (by omega) (by omega) (by omega)

theorem reinsertion (n k s r : Int) (ht : scan n k = true)
    (hs : 0 ≤ s) (hs' : s ≤ 5) (hr : 0 ≤ r)
    (havg : (n-k-s)*r ≤ (n-k-s+r)*M n k) : 0 < margin (n-k-s) (k+s) r := by
  let m := n-k
  let v := rad n k
  obtain ⟨hm,hk,hk',hfour,_,_,_,hv,hb,hv',h₀,hsmall⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
  have hm' : m = n-k := rfl
  have ht' : 7 ≤ omittedTail n := by unfold omittedTail; split <;> omega
  have h₁ : r ≤ v := by
    apply (Int.le_ediv_iff_mul_le (show 0 < n-k-5-M n k by omega)).2
    by_cases small : r ≤ M n k
    · have ha := Int.mul_le_mul_of_nonneg_right small (show 0 ≤ n-k-5-M n k by omega)
      have hq := Int.mul_nonneg (show 0 ≤ M n k by omega) (show 0 ≤ M n k by omega)
      rw [show M n k*(n-k-5-M n k) = (n-k-5)*M n k-M n k*M n k by grind] at ha
      omega
    have ha := Int.mul_nonneg (show 0 ≤ 5-s by omega) (show 0 ≤ r-M n k by omega)
    have he : r*(n-k-5-M n k) = (n-k-5)*M n k + ((n-k-s)*r-(n-k-s+r)*M n k) -
        (5-s)*(r-M n k) := by grind
    omega
  have h₂ := Int.mul_nonneg hs (show 0 ≤ n-4*k+6-2*s by omega)
  have h₃ := Int.mul_nonneg hr (show 0 ≤ 25-5*s by omega)
  have eq : margin (n-k-s) (k+s) r = base m k + r*(2*m-3*k-28-2*r) +
      s*(n-4*k+6-2*s)+r*(25-5*s) := by unfold margin base m; grind
  have hq : 0 < base m k + r*(2*m-3*k-28-2*r) := by
    by_cases hp : 0 ≤ 2*m-3*k-28-2*r
    · have := Int.mul_nonneg hr hp
      change 0 < base m k at hb
      omega
    have h₄ := Int.mul_nonneg (show 0 ≤ v-r by omega)
      (show 0 ≤ 2*(v+r)-(2*m-3*k-28) by omega)
    change 0 < base m k+v*(2*m-3*k-28-2*v) at hv'
    have he : r*(2*m-3*k-28-2*r) = v*(2*m-3*k-28-2*v)+
        (v-r)*(2*(v+r)-(2*m-3*k-28)) := by grind
    omega
  omega

end OrchardAugment
#print axioms OrchardAugment.augmented
#print axioms OrchardAugment.scaled_price
#print axioms OrchardAugment.paired_price
#print axioms OrchardAugment.paired_internal
#print axioms OrchardAugment.first_price
#print axioms OrchardAugment.sparse_price
#print axioms OrchardAugment.internal_price
#print axioms OrchardAugment.eliminate
#print axioms OrchardAugment.checked
#print axioms OrchardAugment.classify
#print axioms OrchardAugment.gap
#print axioms OrchardAugment.reinsertion
