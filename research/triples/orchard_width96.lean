import triples.orchard_fold

/- Uniform loss gap 96, with two bounds on a class using three orbits.
   The second bound keeps the number of triples as well as the rate. -/
namespace OrchardWidth
open OrchardNear (numbers belongs)
set_option maxHeartbeats 34000000
set_option maxRecDepth 12000

def allowance (m : Int) : Int := if m ≤ 161 then 5100 else 5700

theorem crossed {m p q s : Int} (hl : 155 ≤ m) (hu : m ≤ 164) (hm : m = p+q+s)
    (hp : p ≤ q) (hs : 0 ≤ s) (hs' : s ≤ 188-m) :
    95*(m-95) ≤ 96*p+(q-p)*(q-p)+s*(q-s) := by
  have a := Int.mul_nonneg hs (show 0 ≤ m-96-3*s+40 by omega)
  have b := Int.mul_nonneg hs (show 0 ≤ q-p by omega)
  have d : 0 ≤ (2*(q-p)-48)*(2*(q-p)-48) := by
    rcases Int.le_total 0 (2*(q-p)-48) with h|h
    · exact Int.mul_nonneg h h
    exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have eq : 4*(96*p+(q-p)*(q-p)+s*(q-s)) =
      192*m+2*(s*(m-96-3*s+40))-80*s+2*(s*(q-p))+
      (2*(q-p)-48)*(2*(q-p)-48)-2304 := by rw [hm]; grind
  omega

def width (m v : Int) :=
  let t := 344-2*m
  max 1 ((16*m*v-768*v-16*v*v+t*t)/1536+2)

theorem width_bound {m x y z s N : Int} (hm : m = x+y+z+s)
    (hl : x+y ≤ 110) (ho : z ≤ y) (ht : 96*N ≤ 2*(x*y+s*z)) :
    N-y+2 ≤ width m (y+z) := by
  let t := 344-2*m
  have a := Int.mul_nonneg (show 0 ≤ 110-x-y by omega) (show 0 ≤ y-z by omega)
  have b : 0 ≤ (t-4*(y-z))*(t-4*(y-z)) := by
    rcases Int.le_total 0 (t-4*(y-z)) with q|q
    · exact Int.mul_nonneg q q
    exact Int.mul_nonneg_of_nonpos_of_nonpos q q
  have eq : 16*m*(y+z)-768*(y+z)-16*(y+z)*(y+z)+t*t =
      16*(2*(x*y+s*z)-96*y)+32*((110-x-y)*(y-z))+
      (t-4*(y-z))*(t-4*(y-z)) := by
    unfold t
    rw [hm]
    grind
  change N-y+2 ≤ max 1 ((16*m*(y+z)-768*(y+z)-16*(y+z)*(y+z)+t*t)/1536+2)
  omega

def widthOK (m v : Int) : Bool :=
  let G := width m v
  let a := 6*G*(v-4)
  let b := v-4+4*G
  decide (0 < G ∧ 0 < a ∧ 0 < b ∧ a ≤ 73*b ∧
    3*(v-4)*(v-4)*(a-38*b) ≤ 2*allowance m*a)

theorem checked : (numbers 155 164).all (fun m =>
    (numbers 89 110).all (widthOK m)) = true := by decide +kernel

theorem two_rates {m v j u a b : Int} (hj : 0 ≤ j) (ha : 0 < a) (hb : 0 < b)
    (hc : a ≤ 73*b) (hd : 3*(v-4)*(v-4)*(a-38*b) ≤ 2*allowance m*a)
    (ht : 2*u ≤ 3*(v-4)*(v-4)) (hw : b*u ≤ a*j) :
    u ≤ 73*j ∧ u ≤ 38*j+allowance m := by
  constructor
  · have hn := Int.mul_le_mul_of_nonneg_right hc hj
    apply Int.le_of_mul_le_mul_left _ hb
    rw [← Int.mul_assoc b 73,Int.mul_comm b 73,Int.mul_assoc 73]
    rw [Int.mul_assoc 73] at hn
    omega
  by_cases cheap : a ≤ 38*b
  · have hn := Int.mul_le_mul_of_nonneg_right cheap hj
    have hz : u ≤ 38*j := by
      apply Int.le_of_mul_le_mul_left _ hb
      rw [← Int.mul_assoc b 38,Int.mul_comm b 38,Int.mul_assoc 38]
      rw [Int.mul_assoc 38] at hn
      omega
    unfold allowance
    split <;> omega
  have hn := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ a-38*b by omega)
  have hl := Int.le_trans hn hd
  have he : (2*u)*(a-38*b)-2*allowance m*a =
      2*(a*u)-76*(b*u)-2*(a*allowance m) := by grind
  apply Int.le_of_mul_le_mul_left _ ha
  rw [Int.mul_add a,← Int.mul_assoc a 38,Int.mul_comm a 38,Int.mul_assoc 38]
  omega

theorem folded {m v j t l : Int} (hl : 155 ≤ m) (hu : m ≤ 164)
    (hv : 89 ≤ v) (hv' : v ≤ 110) (hj : 0 ≤ j) (ha : 0 ≤ l)
    (h₁ : 4*t ≤ (v-4)*(v-4)) (h₂ : 4*t ≤ l*l)
    (h₃ : t ≤ width m v*(j-l)) : 6*t ≤ 73*j ∧ 6*t ≤ 38*j+allowance m := by
  let G := width m v
  obtain ⟨hg,hp,hq,hr,hs⟩ := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp checked m (belongs hl hu)) v (belongs hv hv'))
  apply two_rates hj hp hq hr hs
  · rw [Int.mul_assoc 3]
    omega
  have h₄ : 4*t ≤ l*(v-4) := by
    rcases Int.le_total l (v-4) with h|h
    · exact Int.le_trans h₂ (Int.mul_le_mul_of_nonneg_left h ha)
    exact Int.le_trans h₁ (Int.mul_le_mul_of_nonneg_right h (by omega))
  have a := Int.mul_le_mul_of_nonneg_left h₄ (show 0 ≤ G by unfold G; omega)
  have b := Int.mul_le_mul_of_nonneg_right h₃ (show 0 ≤ v-4 by omega)
  change (v-4+4*G)*(6*t) ≤ 6*G*(v-4)*j
  have he : 6*G*(v-4)*j-(v-4+4*G)*(6*t) =
      6*(G*(l*(v-4))-G*(4*t))+6*(G*(j-l)*(v-4)-t*(v-4)) := by grind
  unfold G at *
  omega

def extra (m : Int) : Int := if m ≤ 161 then 2480 else 2770
def positions (m y : Int) := max 130 (max (2*m-189) (m-(y+1)/2))
def padding (m : Int) : Int := if m ≤ 161 then 134 else 139

/-- Without a complete pair of order at least 56, each class
    satisfies either the rate 56 or the non-pair quadratic. -/
def Model (m j u : Int) : Prop :=
  0 ≤ j ∧ (u ≤ 56*j ∨
    ((u ≤ 0 ∨ 3 ≤ j) ∧ 2*u ≤ j*j+3 ∧
     ((15*u ≤ OrchardAugment.ranked (padding m)*j ∧ u ≤ 38*j+allowance m) ∨
      (∃ p q s : Int, m = p+q+s ∧ p ≤ q ∧ 0 ≤ s ∧ s ≤ 188-m ∧
        96*p+(q-p)*(q-p)+s*(q-s) < 95*(m-95)) ∨
      u ≤ 10584 ∨
      (∃ x b c s N t l : Int, u = 6*t ∧ m = x+b+c+s ∧ c ≤ b ∧ b ≤ x ∧
        89 ≤ b+c ∧ 45 ≤ b ∧ b*max 0 (2*(x+b)-210) ≤ 410 ∧
        96*N ≤ 2*(x*b+s*c) ∧ 0 ≤ l ∧ l ≤ j ∧ 4*t ≤ (b+c-4)*(b+c-4) ∧
        4*t ≤ l*l ∧ t ≤ (N-b+2)*(j-l)))))

theorem one {m j u : Int} (hl : 155 ≤ m) (hu : m ≤ 164) (h : Model m j u)
    (hh : 56*j < u) : 112 ≤ j ∧ u ≤ 73*j ∧ u ≤ 38*j+allowance m := by
  obtain ⟨hj,h⟩ := h
  obtain ⟨hne,hq,h⟩ := h.resolve_left (by omega)
  have hj' : 112 ≤ j := by
    by_cases small : j ≤ 111
    · have := Int.mul_nonneg (show 0 ≤ j-3 by omega) (show 0 ≤ 111-j by omega)
      have eq : (j-3)*(111-j) = 114*j-j*j-333 := by grind
      omega
    omega
  refine ⟨hj',?_⟩
  rcases h with ⟨hr,hb⟩|⟨p,q,s,hm,hp,hs,hs',hn⟩|small|
    ⟨x,b,c,s,N,t,l,rfl,hm,hc,hb,hv,hb',hg,hN,h₀,h₁,h₂,h₃,h₄⟩
  · have := Int.mul_le_mul_of_nonneg_right
      (show OrchardAugment.ranked (padding m) ≤ 1095 by
        unfold OrchardAugment.ranked padding; split <;> decide) hj
    omega
  · exact False.elim (Int.not_lt.mpr (crossed hl hu hm hp hs hs') hn)
  · have ha : 5100 ≤ allowance m := by unfold allowance; split <;> decide
    by_cases high : 146 ≤ j
    · omega
    have hn := Int.mul_le_mul_of_nonneg_right (show j ≤ 145 by omega) hj
    omega
  have hs : x+b ≤ 110 := by
    by_cases fail : 111 ≤ x+b
    · have := Int.mul_le_mul_of_nonneg_left
        (show 12 ≤ max 0 (2*(x+b)-210) by omega) (show 0 ≤ b by omega)
      omega
    omega
  have hw := width_bound hm hs hc hN
  have last := Int.le_trans h₄ (Int.mul_le_mul_of_nonneg_right hw (show 0 ≤ j-l by omega))
  exact folded hl hu hv (by omega) hj h₀ h₂ h₃ last

theorem gain {m j u : Int} (hl : 155 ≤ m) (hu : m ≤ 164) (h : Model m j u)
    (hh : 56*j < u) : u ≤ 56*j+extra m ∧ u ≤ 129*j-8175 := by
  obtain ⟨hj,ha,hb⟩ := one hl hu h hh
  constructor
  · unfold extra allowance at *
    split <;> omega
  have hq := ((h.2.resolve_left (by omega)).2).1
  by_cases small : j ≤ 146
  · have := Int.mul_nonneg (show 0 ≤ j-112 by omega) (show 0 ≤ 146-j by omega)
    have eq : (j-112)*(146-j) = 258*j-j*j-16352 := by grind
    omega
  omega

inductive Classes (m : Int) : Int → Int → Prop where
  | empty : Classes m 0 0
  | add {j u b M} : Model m j u → Classes m b M → Classes m (j+b) (u+M)

theorem combined {m b M : Int} (hl : 155 ≤ m) (hu : m ≤ 164) (h : Classes m b M) :
    0 ≤ b ∧ (M ≤ 56*b ∨ (M ≤ 56*b+extra m ∧ M ≤ 129*b-8175) ∨ M ≤ 129*b-16350) := by
  induction h with
  | empty => omega
  | @add j u b M model _ ih =>
    have := model.1
    by_cases high : 56*j < u
    · have := gain hl hu model high
      omega
    omega

/-- A full pair in the two components can lose either a whole coset
    or at most twice the number of positions outside the pair. -/
def Accounts (m y b M : Int) : Prop :=
  Classes m b M ∨
    ∃ N j u : Int, 56 ≤ N ∧ (N ≤ y ∨ y ≤ 2*(m-2*N)) ∧
      (N ≤ 68 → u ≤ 59*j+1700) ∧
      (max (m-N) (2*(m-2*N)+3) ≤ 108 → M-u ≤ 59*(b-j))

theorem rates {m y b M : Int} (hl : 155 ≤ m) (hu : m ≤ 164)
    (hy : y ≤ 68) (hz : m-(y+1)/2 ≤ 137) (h : Accounts m y b M) :
    M ≤ 56*b+extra m ∨ M ≤ 129*b-16350 ∨ M ≤ 59*b+1700 := by
  rcases h with h|⟨N,j,u,hn,he,ha,hb⟩
  · have := combined hl hu h
    have : 0 ≤ extra m := by unfold extra; split <;> decide
    omega
  have := ha (by omega)
  have := hb (by omega)
  omega

end OrchardWidth
#print axioms OrchardWidth.crossed
#print axioms OrchardWidth.folded
#print axioms OrchardWidth.one
#print axioms OrchardWidth.gain
#print axioms OrchardWidth.combined
#print axioms OrchardWidth.rates
