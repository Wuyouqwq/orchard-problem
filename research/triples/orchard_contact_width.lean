import triples.orchard_fold

/- At a contact the two ends are also available in the folded pencil.
   The width increases by two, while the two larger populations
   together occupy at most 108 positions in a large class. -/
namespace OrchardOpenWidth
open OrchardNear (numbers belongs)
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

theorem crossed {m p q s : Int} (hl : 153 ≤ m) (hu : m ≤ 162) (hm : m = p+q+s)
    (hp : p ≤ q) (hs : 0 ≤ s) (hs' : s ≤ 188-m) :
    95*(m-95) ≤ 96*p+(q-p)*(q-p)+s*(q-s) := by
  have a := Int.mul_nonneg hs (show 0 ≤ m-96-3*s+48 by omega)
  have b := Int.mul_nonneg hs (show 0 ≤ q-p by omega)
  have d : 0 ≤ (2*(q-p)-48)*(2*(q-p)-48) := by
    rcases Int.le_total 0 (2*(q-p)-48) with h|h
    · exact Int.mul_nonneg h h
    exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have eq : 4*(96*p+(q-p)*(q-p)+s*(q-s)) =
      192*m+2*(s*(m-96-3*s+48))-96*s+2*(s*(q-p))+
      (2*(q-p)-48)*(2*(q-p)-48)-2304 := by rw [hm]; grind
  omega

def width (m v : Int) :=
  let t := 336-2*m
  max 1 ((16*m*v-768*v-16*v*v+t*t)/1536+4)

theorem width_bound {m x y z s N : Int} (hm : m = x+y+z+s)
    (hl : x+y ≤ 108) (ho : z ≤ y) (ht : 96*N ≤ 2*(x*y+s*z)) :
    N-y+4 ≤ width m (y+z) := by
  let t := 336-2*m
  have a := Int.mul_nonneg (show 0 ≤ 108-x-y by omega) (show 0 ≤ y-z by omega)
  have b : 0 ≤ (t-4*(y-z))*(t-4*(y-z)) := by
    rcases Int.le_total 0 (t-4*(y-z)) with q|q
    · exact Int.mul_nonneg q q
    exact Int.mul_nonneg_of_nonpos_of_nonpos q q
  have eq : 16*m*(y+z)-768*(y+z)-16*(y+z)*(y+z)+t*t =
      16*(2*(x*y+s*z)-96*y)+32*((108-x-y)*(y-z))+
      (t-4*(y-z))*(t-4*(y-z)) := by
    unfold t
    rw [hm]
    grind
  change N-y+4 ≤ max 1 ((16*m*(y+z)-768*(y+z)-16*(y+z)*(y+z)+t*t)/1536+4)
  omega


def step (m : Int) : Int :=
  if m ≤ 157 then 6875 else if m ≤ 158 then 6895 else if m ≤ 160 then 7100 else 7300
def positions (m y : Int) := max (2*m-189) (m-(y+1)/2)
def rankRate (a : Int) : Int :=
  if a ≤ 129 then 6875 else if a ≤ 130 then 6895 else if a ≤ 131 then 7100 else 7300
def price (m y : Int) := max (step m) (rankRate (positions m y))

def widthOK (m v : Int) : Bool :=
  let G := width m v
  let a := 6*G*(v-4)
  let b := v-4+4*G
  decide (0 < G ∧ 0 < b ∧ 100*a ≤ step m*b)

theorem checked : (numbers 153 162).all (fun m =>
    (numbers 83 108).all (widthOK m)) = true := by decide +kernel

theorem folded {m v j t l : Int} (hl : 153 ≤ m) (hu : m ≤ 162)
    (hv : 83 ≤ v) (hv' : v ≤ 108) (hj : 0 ≤ j) (ha : 0 ≤ l)
    (h₁ : 4*t ≤ (v-4)*(v-4)) (h₂ : 4*t ≤ l*l)
    (h₃ : t ≤ width m v*(j-l)) : 100*(6*t) ≤ step m*j := by
  let G := width m v
  obtain ⟨hg,hq,hr⟩ := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp checked m (belongs hl hu)) v (belongs hv hv'))
  have h₄ : 4*t ≤ l*(v-4) := by
    rcases Int.le_total l (v-4) with h|h
    · exact Int.le_trans h₂ (Int.mul_le_mul_of_nonneg_left h ha)
    exact Int.le_trans h₁ (Int.mul_le_mul_of_nonneg_right h (by omega))
  have a := Int.mul_le_mul_of_nonneg_left h₄ (show 0 ≤ G by unfold G; omega)
  have b := Int.mul_le_mul_of_nonneg_right h₃ (show 0 ≤ v-4 by omega)
  have he : 6*G*(v-4)*j-(v-4+4*G)*(6*t) =
      6*(G*(l*(v-4))-G*(4*t))+6*(G*(j-l)*(v-4)-t*(v-4)) := by grind
  have hs := Int.mul_le_mul_of_nonneg_right hr hj
  rw [Int.mul_assoc 100] at hs
  apply Int.le_of_mul_le_mul_left _ hq
  have iden : (v-4+4*G)*(step m*j-100*(6*t)) = (step m*(v-4+4*G))*j - 100*((v-4+4*G)*(6*t)) := by grind
  rw [← Int.sub_nonneg,← Int.mul_sub]
  unfold G at *
  omega


def Model (m y j u : Int) : Prop :=
  0 ≤ j ∧ (100*u ≤ rankRate (positions m y)*j ∨
    (∃ p q s : Int, m = p+q+s ∧ p ≤ q ∧ 0 ≤ s ∧ s ≤ 188-m ∧
      96*p+(q-p)*(q-p)+s*(q-s) < 95*(m-95)) ∨
    (2*u ≤ j*j+3 ∧ u ≤ 9306 ∧ (j=0 → u=0)) ∨
    (∃ a b c s N t l : Int, u = 6*t ∧ m = a+b+c+s ∧ c ≤ b ∧ b ≤ a ∧
      83 ≤ b+c ∧ 42 ≤ b ∧ b*max 0 (2*(a+b)-207) ≤ 404 ∧
      96*N ≤ 2*(a*b+s*c) ∧ 0 ≤ l ∧ l ≤ j ∧ 4*t ≤ (b+c-4)*(b+c-4) ∧
      4*t ≤ l*l ∧ t ≤ (N-b+4)*(j-l)))

theorem one {m y j u : Int} (hl : 153 ≤ m) (hu : m ≤ 162) (h : Model m y j u) :
    100*u ≤ price m y*j := by
  obtain ⟨hj,h⟩ := h
  have hs := Int.mul_le_mul_of_nonneg_right
    (show step m ≤ price m y by unfold price; omega) hj
  rcases h with h|⟨p,q,s,hm,hp,ha,hb,hn⟩|⟨hq,hm,hz⟩|
    ⟨a,b,c,s,N,t,l,rfl,hm,hc,hb,hv,hb',hg,hN,h₀,h₁,h₂,h₃,h₄⟩
  · exact Int.le_trans h (Int.mul_le_mul_of_nonneg_right (by unfold price; omega) hj)
  · exact False.elim (Int.not_lt.mpr (crossed hl hu hm hp ha hb) hn)
  · have := Int.mul_le_mul_of_nonneg_right
      (show 6875 ≤ step m by unfold step; split <;> omega) hj
    by_cases high : 136 ≤ j
    · omega
    have hh := Int.mul_le_mul_of_nonneg_right (show j ≤ 135 by omega) hj
    by_cases zero : j=0
    · have := hz zero
      omega
    by_cases hj' : j=1
    · subst j
      omega
    omega
  have top : a+b ≤ 108 := by
    by_cases fail : 109 ≤ a+b
    · have := Int.mul_le_mul_of_nonneg_left
        (show 11 ≤ max 0 (2*(a+b)-207) by omega) (show 0 ≤ b by omega)
      omega
    omega
  have hw := width_bound hm top hc hN
  have last := Int.le_trans h₄ (Int.mul_le_mul_of_nonneg_right hw (show 0 ≤ j-l by omega))
  exact Int.le_trans (folded hl hu hv (by omega) hj h₀ h₂ h₃ last) hs

inductive Classes (m y : Int) : Int → Int → Prop where
  | empty : Classes m y 0 0
  | add {j u b M} : Model m y j u → Classes m y b M → Classes m y (j+b) (u+M)

def Accounts (m y b M : Int) : Prop :=
  Classes m y b M ∨
    ∃ N j u : Int, 56 ≤ N ∧ (N ≤ y ∨ y ≤ 2*(m-2*N)) ∧
      (N ≤ 66 → u ≤ 60*j+1900) ∧
      (max (m-N) (2*(m-2*N)+3) ≤ 107 → M-u ≤ 60*(b-j))

theorem rates {m y b M : Int} (hl : 153 ≤ m) (hu : m ≤ 162)
    (hy : y ≤ 66) (hz : m-(y+1)/2 ≤ 133) (h : Accounts m y b M) :
    100*M ≤ price m y*b ∨ M ≤ 60*b+1900 := by
  rcases h with h|⟨N,j,u,hn,he,ha,hb⟩
  · left
    induction h with
    | empty => simp
    | add hx _ ih =>
      have hi := one hl hu hx
      rw [Int.mul_add (price m y)]
      omega
  have := ha (by omega)
  have := hb (by omega)
  omega

end OrchardOpenWidth
#print axioms OrchardOpenWidth.crossed
#print axioms OrchardOpenWidth.width_bound
#print axioms OrchardOpenWidth.folded
#print axioms OrchardOpenWidth.rates
