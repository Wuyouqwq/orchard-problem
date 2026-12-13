import triples.orchard_ranked

/- A large class in the intermediate translation range.  A complete
   folded pencil has N directions.  The two occupied partner sets
   force an upper bound on the number usable in one original path. -/
namespace OrchardFold
open OrchardAugment (ranked)
open OrchardNear (numbers belongs)
set_option maxHeartbeats 30000000

/-- At 210..224 the order test has a variable loss gap.
    For the next three keep the earlier rate. -/
def high (early : Bool) (m : Int) : Int :=
  if early then if m ≤ 165 then 97 else if m ≤ 167 then 100 else 101 else 102
def ceiling (early : Bool) : Int := if early then 117 else 118
def positions (early : Bool) (m y : Int) :=
  max (max 130 (2*m-2*high early m+3)) (m-(y+1)/2)
def tri (early : Bool) (m : Int) : Int :=
  if early then (if m = 172 then 1128 else max 1095 (16*m-1616))
  else max 1125 (13*m-1113)
def rate (early : Bool) (m y : Int) :=
  max (ranked (positions early m y)) (tri early m)

/-- A simultaneous lower bound for both ranges, using only 100
    failures for each matched pair of rows. -/
theorem crossed {m p q s : Int} (hl : 157 ≤ m) (hu : m ≤ 178)
    (hm : m = p+q+s) (hp : p ≤ q) (hs : 0 ≤ s) (hs' : s ≤ 200-m) (hs₀ : s ≤ 34) :
    99*(m-99) ≤ 100*p+(q-p)*(q-p)+s*(q-s) := by
  have b := Int.mul_nonneg hs (show 0 ≤ q-p by omega)
  have d : 0 ≤ (2*(q-p)-50)*(2*(q-p)-50) := by
    rcases Int.le_total 0 (2*(q-p)-50) with h|h
    · exact Int.mul_nonneg h h
    exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have eq : 4*(100*p+(q-p)*(q-p)+s*(q-s)) =
      200*m+2*(s*(m-100-3*s+41))-82*s+2*(s*(q-p))+
        (2*(q-p)-50)*(2*(q-p)-50)-2500 := by rw [hm]; grind
  by_cases h : 161 ≤ m
  · have a := Int.mul_nonneg hs (show 0 ≤ m-100-3*s+41 by omega)
    omega
  have a := Int.mul_nonneg hs (show 0 ≤ m-100-3*s+45 by omega)
  rw [show s*(m-100-3*s+45) = s*(m-100-3*s+41)+4*s by grind] at a
  omega

/-- The lower sizes use a shorter translation gap. -/
theorem crossed97 {m p q s : Int} (hl : 157 ≤ m) (hu : m ≤ 165)
    (hm : m = p+q+s) (hp : p ≤ q) (hs : 0 ≤ s) (hs' : s ≤ 190-m) :
    96*(m-96) ≤ 97*p+(q-p)*(q-p)+s*(q-s) := by
  have a := Int.mul_nonneg hs (show 0 ≤ m-97-3*s+39 by omega)
  have b := Int.mul_nonneg hs (show 0 ≤ q-p by omega)
  have d : 0 ≤ (2*(q-p)-49)*(2*(q-p)-49) := by
    rcases Int.le_total 0 (2*(q-p)-49) with h|h
    · exact Int.mul_nonneg h h
    exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have eq : 4*(97*p+(q-p)*(q-p)+s*(q-s)) =
      194*m+2*(s*(m-97-3*s+39))-78*s+2*(s*(q-p))+2*(q-p)+
        (2*(q-p)-49)*(2*(q-p)-49)-2401 := by rw [hm]; grind
  omega

def width (early : Bool) (m v : Int) :=
  let h := high early m
  let z := 4*ceiling early-h-2*m
  max 1 ((16*m*v-8*h*v-16*v*v+z*z)/(16*h)+2)

/-- Sum the products over the whole low translation class before
    discarding the difference of the two smaller populations. -/
theorem width_bound {early : Bool} {m x y z s N : Int} (hm : m = x+y+z+s)
    (hl : x+y ≤ ceiling early) (ho : z ≤ y) (ht : high early m*N ≤ 2*(x*y+s*z)) :
    N-y+2 ≤ width early m (y+z) := by
  let h := high early m
  let t := 4*ceiling early-h-2*m
  have a := Int.mul_nonneg (show 0 ≤ ceiling early-x-y by omega) (show 0 ≤ y-z by omega)
  have b : 0 ≤ (t-4*(y-z))*(t-4*(y-z)) := by
    rcases Int.le_total 0 (t-4*(y-z)) with q|q
    · exact Int.mul_nonneg q q
    exact Int.mul_nonneg_of_nonpos_of_nonpos q q
  have eq : 16*m*(y+z)-8*h*(y+z)-16*(y+z)*(y+z)+t*t =
      16*(2*(x*y+s*z)-h*y)+32*((ceiling early-x-y)*(y-z))+
      (t-4*(y-z))*(t-4*(y-z)) := by
    unfold t
    generalize hh : h = g
    rw [hm]
    grind
  change N-y+2 ≤ max 1 ((16*m*(y+z)-8*h*(y+z)-16*(y+z)*(y+z)+t*t)/(16*h)+2)
  change h*N ≤ 2*(x*y+s*z) at ht
  have values : h = 97 ∨ h = 100 ∨ h = 101 ∨ h = 102 := by
    unfold h high
    repeat' first | omega | split
  rcases values with q|q|q|q <;> rw [q] at ht eq ⊢ <;> omega

def widthOK (early : Bool) (m v : Int) : Bool :=
  let G := width early m v
  decide (0 < G ∧ 90*G*(v-4) ≤ tri early m*(v-4+4*G))
theorem checked : [true,false].all (fun early =>
    (numbers 157 178).all (fun m =>
      (numbers 89 (ceiling early)).all (widthOK early m))) = true := by decide +kernel

theorem folded {early : Bool} {m v j t l : Int} (hl : 157 ≤ m) (hu : m ≤ 178)
    (hv : 89 ≤ v) (hv' : v ≤ ceiling early) (hj : 0 ≤ j) (ha : 0 ≤ l)
    (h₁ : 4*t ≤ (v-4)*(v-4)) (h₂ : 4*t ≤ l*l)
    (h₃ : t ≤ width early m v*(j-l)) : 15*(6*t) ≤ tri early m*j := by
  let G := width early m v
  obtain ⟨hg,hr⟩ := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked early (by cases early <;> simp)) m (belongs hl hu)) v (belongs hv hv'))
  have h₄ : 4*t ≤ l*(v-4) := by
    rcases Int.le_total l (v-4) with h|h
    · exact Int.le_trans h₂ (Int.mul_le_mul_of_nonneg_left h ha)
    exact Int.le_trans h₁ (Int.mul_le_mul_of_nonneg_right h (by omega))
  have a := Int.mul_le_mul_of_nonneg_left h₄ (show 0 ≤ G by exact Int.le_of_lt hg)
  have b := Int.mul_le_mul_of_nonneg_right h₃ (show 0 ≤ v-4 by omega)
  have eq : G*(l*(v-4))+G*(j-l)*(v-4) = G*(v-4)*j := by grind
  have e : t*(v-4+4*G) = t*(v-4)+G*(4*t) := by grind
  have h₅ := Int.mul_le_mul_of_nonneg_right hr hj
  have h₆ := Int.mul_le_mul_of_nonneg_left
    (show t*(v-4+4*G) ≤ G*(v-4)*j by unfold G at *; omega) (show (0:Int) ≤ 90 by decide)
  have hp : 0 < v-4+4*G := by unfold G; omega
  apply Int.le_of_mul_le_mul_right _ hp
  calc
    15*(6*t)*(v-4+4*G) = 90*(t*(v-4+4*G)) := by grind
    _ ≤ 90*(G*(v-4)*j) := h₆
    _ = 90*G*(v-4)*j := by grind
    _ ≤ tri early m*(v-4+4*G)*j := h₅
    _ = tri early m*j*(v-4+4*G) := by grind

/-- The geometric inputs here are the population counts, the bounds
    from the ordered rows, and the projected path counts. -/
def Model (early : Bool) (m y j u : Int) : Prop :=
  0 ≤ j ∧
   (15*u ≤ ranked (positions early m y)*j ∨
    (∃ p q s : Int, m = p+q+s ∧ p ≤ q ∧ 0 ≤ s ∧ s ≤ 200-m ∧ s ≤ 34 ∧
      100*p+(q-p)*(q-p)+s*(q-s) < 99*(m-99)) ∨
    (2*u ≤ j*j+3 ∧ u ≤ 10584 ∧ (u ≤ 0 ∨ 3 ≤ j)) ∨
    (∃ x b c s N t l : Int, u = 6*t ∧ m = x+b+c+s ∧ c ≤ b ∧ b ≤ x ∧
      89 ≤ b+c ∧ 45 ≤ b ∧ b*max 0 (2*(x+b)-(2*ceiling early-8)) ≤ 446 ∧
      high early m*N ≤ 2*(x*b+s*c) ∧ 0 ≤ l ∧ l ≤ j ∧ 4*t ≤ (b+c-4)*(b+c-4) ∧
      4*t ≤ l*l ∧ t ≤ (N-b+2)*(j-l)))

theorem one {early : Bool} {m y j u : Int} (hl : 157 ≤ m) (hu : m ≤ 178) (h : Model early m y j u) :
    15*u ≤ rate early m y*j := by
  obtain ⟨hj,h⟩ := h
  have ht := Int.mul_le_mul_of_nonneg_right (show tri early m ≤ rate early m y by unfold rate; omega) hj
  rcases h with lo|⟨p,q,s,hm,hp,hs,hs',hs₀,hn⟩|⟨hq,hc,hj'⟩|
    ⟨x,b,c,s,N,t,l,rfl,hm,hc,hb,hv,hb',hg,hN,h₀,h₁,h₂,h₃,h₄⟩
  · exact Int.le_trans lo (Int.mul_le_mul_of_nonneg_right
      (show ranked (positions early m y) ≤ rate early m y by unfold rate; omega) hj)
  · exact False.elim (Int.not_lt.mpr (crossed hl hu hm hp hs hs' hs₀) hn)
  · have := Int.mul_le_mul_of_nonneg_right (show 1095 ≤ tri early m by unfold tri; repeat' first | omega | split) hj
    by_cases high : 146 ≤ j
    · omega
    have hb := Int.mul_le_mul_of_nonneg_right (show j ≤ 145 by omega) hj
    omega
  have hs : x+b ≤ ceiling early := by
    by_cases fail : ceiling early+1 ≤ x+b
    · have := Int.mul_le_mul_of_nonneg_left
        (show 10 ≤ max 0 (2*(x+b)-(2*ceiling early-8)) by omega) (show 0 ≤ b by omega)
      omega
    omega
  have hw := width_bound hm hs hc hN
  have last := Int.le_trans h₄ (Int.mul_le_mul_of_nonneg_right hw (show 0 ≤ j-l by omega))
  exact Int.le_trans (folded (early := early) hl hu hv (by omega) hj h₀ h₂ h₃ last) ht

inductive Classes (early : Bool) (m y : Int) : Int → Int → Prop where
  | empty : Classes early m y 0 0
  | add {j u b M} : Model early m y j u → Classes early m y b M → Classes early m y (j+b) (u+M)

theorem combined {early : Bool} {m y b M : Int} (hl : 157 ≤ m) (hu : m ≤ 178) (h : Classes early m y b M) :
    15*M ≤ rate early m y*b := by
  induction h with
  | empty => simp
  | @add j u b M model _ ih =>
    have := one hl hu model
    rw [Int.mul_add (rate early m y)]
    omega

end OrchardFold
#print axioms OrchardFold.crossed97
#print axioms OrchardFold.crossed
#print axioms OrchardFold.width_bound
#print axioms OrchardFold.checked
#print axioms OrchardFold.folded
#print axioms OrchardFold.one
#print axioms OrchardFold.combined
