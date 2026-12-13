import triples.orchard_ranked

/- A large class in the intermediate translation range.  A complete
   folded pencil has N directions.  The two occupied partner sets
   force an upper bound on the number usable in one original path. -/
namespace OrchardFold
open OrchardAugment (ranked)
open OrchardNear (numbers belongs)
set_option maxHeartbeats 30000000

def positions (m y : Int) := max (2*m-201) (m-(y+1)/2)
def tri (m : Int) := max 1125 (13*m-1113)
def rate (m y : Int) := max (ranked (positions m y)) (tri m)

/-- The exceptional translation between two orbits gives 102
    failures on each matched pair of rows. The unmatched repeated
    rows and the rows outside both orbits give disjoint further costs. -/
theorem crossed {m p q s : Int} (hl : 167 ≤ m) (hu : m ≤ 178)
    (hm : m = p+q+s) (hp : p ≤ q) (hs : 0 ≤ s) (hs' : s ≤ 200-m) :
    101*(m-101) ≤ 102*p+(q-p)*(q-p)+s*(q-s) := by
  have a := Int.mul_nonneg hs (show 0 ≤ m-102-3*s+34 by omega)
  have b := Int.mul_nonneg hs (show 0 ≤ q-p by omega)
  have d : 0 ≤ (2*(q-p)-51)*(2*(q-p)-51) := by
    rcases Int.le_total 0 (2*(q-p)-51) with h|h
    · exact Int.mul_nonneg h h
    exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have eq : 4*(102*p+(q-p)*(q-p)+s*(q-s)) =
      204*m+2*(s*(m-102-3*s+34))-68*s+2*(s*(q-p))+
        (2*(q-p)-51)*(2*(q-p)-51)-2601 := by rw [hm]; grind
  omega

def width (m v : Int) :=
  max 1 ((4*(m-51)*v-4*v*v+(185-m)*(185-m))/408+2)

/-- The sum of products from the shift between three orbits. -/
theorem width_bound {m x y z s N : Int} (hm : m = x+y+z+s)
    (hl : x+y ≤ 118) (ho : z ≤ y) (h : 51*N ≤ x*y+s*z) :
    N-y+2 ≤ width m (y+z) := by
  have a := Int.mul_nonneg (show 0 ≤ 118-x-y by omega) (show 0 ≤ y-z by omega)
  have b : 0 ≤ (185-m-2*(y-z))*(185-m-2*(y-z)) := by
    rcases Int.le_total 0 (185-m-2*(y-z)) with t|t
    · exact Int.mul_nonneg t t
    exact Int.mul_nonneg_of_nonpos_of_nonpos t t
  have eq : 4*(m-51)*(y+z)-4*(y+z)*(y+z)+(185-m)*(185-m) =
      8*(x*y+s*z-51*y)+8*((118-x-y)*(y-z))+
      (185-m-2*(y-z))*(185-m-2*(y-z)) := by rw [hm]; grind
  unfold width
  omega

def widthOK (m v : Int) : Bool :=
  let G := width m v
  decide (0 < G ∧ 90*G*(v-4) ≤ tri m*(v-4+4*G))
theorem checked : (numbers 167 178).all (fun m =>
    (numbers 89 118).all (widthOK m)) = true := by decide +kernel

theorem folded {m v j t l : Int} (hl : 167 ≤ m) (hu : m ≤ 178)
    (hv : 89 ≤ v) (hv' : v ≤ 118) (hj : 0 ≤ j) (ha : 0 ≤ l)
    (h₁ : 4*t ≤ (v-4)*(v-4)) (h₂ : 4*t ≤ l*l)
    (h₃ : t ≤ width m v*(j-l)) : 15*(6*t) ≤ tri m*j := by
  let G := width m v
  obtain ⟨hg,hr⟩ := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp checked m (belongs hl hu)) v (belongs hv hv'))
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
    _ ≤ tri m*(v-4+4*G)*j := h₅
    _ = tri m*j*(v-4+4*G) := by grind

/-- The geometric inputs here are the population counts, the bounds
    from the ordered rows, and the projected path counts. -/
def Model (m y j u : Int) : Prop :=
  0 ≤ j ∧
   (15*u ≤ ranked (positions m y)*j ∨
    (∃ p q s : Int, m = p+q+s ∧ p ≤ q ∧ 0 ≤ s ∧ s ≤ 200-m ∧
      102*p+(q-p)*(q-p)+s*(q-s) < 101*(m-101)) ∨
    (2*u ≤ j*j+3 ∧ u ≤ 10800 ∧ (u ≤ 0 ∨ 3 ≤ j)) ∨
    (∃ x b c s N t l : Int, u = 6*t ∧ m = x+b+c+s ∧ c ≤ b ∧ b ≤ x ∧
      89 ≤ b+c ∧ 45 ≤ b ∧ b*max 0 (2*(x+b)-228) ≤ 446 ∧
      51*N ≤ x*b+s*c ∧ 0 ≤ l ∧ l ≤ j ∧ 4*t ≤ (b+c-4)*(b+c-4) ∧
      4*t ≤ l*l ∧ t ≤ (N-b+2)*(j-l)))

theorem one {m y j u : Int} (hl : 167 ≤ m) (hu : m ≤ 178) (h : Model m y j u) :
    15*u ≤ rate m y*j := by
  obtain ⟨hj,h⟩ := h
  have ht := Int.mul_le_mul_of_nonneg_right (show tri m ≤ rate m y by unfold rate; omega) hj
  rcases h with lo|⟨p,q,s,hm,hp,hs,hs',hn⟩|⟨hq,hc,hj'⟩|
    ⟨x,b,c,s,N,t,l,rfl,hm,hc,hb,hv,hb',hg,hN,h₀,h₁,h₂,h₃,h₄⟩
  · exact Int.le_trans lo (Int.mul_le_mul_of_nonneg_right
      (show ranked (positions m y) ≤ rate m y by unfold rate; omega) hj)
  · exact False.elim (Int.not_lt.mpr (crossed hl hu hm hp hs hs') hn)
  · have := Int.mul_le_mul_of_nonneg_right (show 1125 ≤ tri m by unfold tri; omega) hj
    by_cases high : 150 ≤ j
    · omega
    have hb := Int.mul_le_mul_of_nonneg_right (show j ≤ 149 by omega) hj
    omega
  have hs : x+b ≤ 118 := by
    by_cases fail : 119 ≤ x+b
    · have := Int.mul_le_mul_of_nonneg_left
        (show 10 ≤ max 0 (2*(x+b)-228) by omega) (show 0 ≤ b by omega)
      omega
    omega
  have hw := width_bound hm hs hc hN
  have last := Int.le_trans h₄ (Int.mul_le_mul_of_nonneg_right hw (show 0 ≤ j-l by omega))
  exact Int.le_trans (folded hl hu hv (by omega) hj h₀ h₂ h₃ last) ht

inductive Classes (m y : Int) : Int → Int → Prop where
  | empty : Classes m y 0 0
  | add {j u b M} : Model m y j u → Classes m y b M → Classes m y (j+b) (u+M)

theorem combined {m y b M : Int} (hl : 167 ≤ m) (hu : m ≤ 178) (h : Classes m y b M) :
    15*M ≤ rate m y*b := by
  induction h with
  | empty => simp
  | @add j u b M model _ ih =>
    have := one hl hu model
    rw [Int.mul_add (rate m y)]
    omega

end OrchardFold
#print axioms OrchardFold.crossed
#print axioms OrchardFold.width_bound
#print axioms OrchardFold.checked
#print axioms OrchardFold.folded
#print axioms OrchardFold.one
#print axioms OrchardFold.combined
