import triples.orchard_five_data

/- Secondary counts are doubled, so a pure end costs three.
   Primary counts retain their original units. The small mixed
   certificates use the vertices of the degree calculation. -/
namespace OrchardFive
open OrchardBlend (Size Count Cost Bounds Block Slice score weights charge band)
open OrchardNear (bonus)
open OrchardRays (J)
open OrchardMesh (Z)
open OrchardRange (Profile)
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000

def tax (b : Block) (s : Slice) := if b.low=0 then 0 else s.u
def price (b : Block) (s : Slice) : Cost :=
  ⟨1000,18000+9*s.l+(if b.low=0 then s.u else 0),s.l,tax b s⟩
def mainPrice (s : Slice) : Cost := ⟨1000-s.u,18000+9*s.l+4*s.u,0,0⟩
def mix (s : Slice) : Cost := ⟨1000,18000+9*s.l,s.l,s.u⟩
def eligible (s : Slice) := 0 ≤ s.l ∧ s.l ≤ 550 ∧ 0 ≤ s.u ∧ s.u ≤ 1000
def B (z : Size) := 27*(z.a-9)
def twice (z : Size) : Size := ⟨z.a,z.r,2*z.e,2*z.d⟩
def capacity (b : Block) (z : Size) := if b.low=0 then 2*z.d else 2*B z

def Short (z : Size) (v : Count) : Prop :=
  (v.w ≤ 18*v.j ∧ 20*(v.w-18*v.j)+11*(v.c-9*v.j) ≤ 0 ∧ 0 ≤ v.t) ∨
    ∃ a ∈ atoms z.a, ∃ h : Int, 0 ≤ h ∧
      v.w+h+2*a.loss ≤ 18*v.j ∧ v.c-9*v.j ≤ 2*a.gain ∧ a.paid ≤ v.t+h

def shape (z : Size) (v : Count) : Prop :=
  0 ≤ v.j ∧ 500*v.w ≤ z.r*v.j ∧ v.c ≤ 2*B z ∧
  v.c-9*v.j ≤ 2*B z-18*z.a ∧ v.w-v.t ≤ 2*B z ∧
  z.a*(v.w-v.t) ≤ B z*v.j

def Admissible (b : Block) (z : Size) (v : Count) : Prop :=
  Bounds (twice z) (capacity b z) (b.low != 0) v ∧
  (b.low ≠ 0 → if z.a < 42 then Short z v else shape z v)

def up (a d : Int) := -((-a)/d)

theorem ceil_ge (x : Int) {d : Int} (hd : 0 < d) : x ≤ d*up x d := by
  have h := Int.ediv_mul_le (-x) (show d ≠ 0 by omega)
  rw [show d*up x d = -((-x)/d*d) by unfold up; grind]
  omega

def atomCost (s : Slice) (a : Atom) := up (2*s.l*a.gain-s.u*a.paid) 2000-a.loss

def shortCost (s : Slice) : List Atom → Int
  | [] => 0
  | a::as => max (atomCost s a) (shortCost s as)

theorem list_cost (s : Slice) (xs : List Atom) :
    0 ≤ shortCost s xs ∧ ∀ a ∈ xs, atomCost s a ≤ shortCost s xs := by
  induction xs with
  | nil => simp [shortCost]
  | cons x xs ih =>
    rw [shortCost]
    refine ⟨by omega,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · omega
    have := ih.2 a h
    omega

theorem short_charge {z : Size} {v : Count} {s : Slice}
    (hs : eligible s) (hv : Short z v) :
    score (mix s) v ≤ 2000*shortCost s (atoms z.a) := by
  obtain ⟨hl,hu,hl',hu'⟩ := hs
  have h := list_cost s (atoms z.a)
  simp only [score, mix]
  rcases hv with ⟨h₁,h₂,h₃⟩|⟨a,ha,t,ht,h₁,h₂,h₃⟩
  · have hx := Int.mul_nonneg hl' h₃
    have hy := Int.mul_nonneg (show 0 ≤ 18*v.j-v.w by omega)
      (show 0 ≤ 11000-20*s.l by omega)
    have hz := Int.mul_le_mul_of_nonneg_left h₂ hl
    grind
  · have hx := Int.mul_le_mul_of_nonneg_left h₂ hl
    have hy := Int.mul_le_mul_of_nonneg_left h₃ hl'
    have hz := Int.mul_nonneg ht (show 0 ≤ 1000-s.u by omega)
    have hc := h.2 a ha
    unfold atomCost at hc
    have hf := ceil_ge (2*s.l*a.gain-s.u*a.paid) (show 0 < (2000:Int) by decide)
    grind

def slope (s : Slice) (z : Size) := (1000-s.u)*z.r-9000000
def side (s : Slice) (z : Size) :=
  500*(s.l+s.u)*B z-4500*s.l*z.a+max (slope s z*z.a) (-500*s.u*B z)

theorem side_charge {z : Size} {v : Count} {s : Slice}
    (ha : 0 < z.a) (hs : eligible s) (hv : shape z v)
    (hk : slope s z ≤ 4500*s.l) :
    score (mix s) v ≤ 2000*up (side s z) 500000 := by
  obtain ⟨hl,_,hl',hu⟩ := hs
  obtain ⟨hj,hr,hc,hc',ht,ht'⟩ := hv
  have h := ceil_ge (side s z) (show 0 < (500000:Int) by decide)
  suffices h₀ : 500*score (mix s) v ≤ 2*side s z by omega
  have hv := Int.mul_le_mul_of_nonneg_left hr (show 0 ≤ 1000-s.u by omega)
  let f := slope s z
  have hs₁ : 500*score (mix s) v ≤
      f*v.j+500*s.l*(v.c-9*v.j)+500*s.u*(v.w-v.t) := by
    simp only [score,mix, f,slope]
    grind
  change f ≤ _ at hk
  have hmax : f*z.a ≤ max (f*z.a) (-500*s.u*B z) := Int.le_max_left _ _
  have hmin : -500*s.u*B z ≤ max (f*z.a) (-500*s.u*B z) := Int.le_max_right _ _
  unfold side
  by_cases hlarge : 2*z.a ≤ v.j
  · have h₁ := Int.mul_le_mul_of_nonneg_left hc hl
    have h₂ := Int.mul_le_mul_of_nonneg_left ht hl'
    have h₃ := Int.mul_nonneg (show 0 ≤ 4500*s.l-f by omega) (show 0 ≤ v.j-2*z.a by omega)
    grind
  have h₁ := Int.mul_le_mul_of_nonneg_left hc' hl
  have h₂ := Int.mul_le_mul_of_nonneg_left ht' hl'
  have h₃ : f*v.j+500*s.u*(v.w-v.t) ≤
      2*(max (f*z.a) (-500*s.u*B z)+500*s.u*B z) := by
    have h₄ := Int.mul_le_mul_of_nonneg_right
      (show f*z.a+500*s.u*B z ≤ max (f*z.a) (-500*s.u*B z)+500*s.u*B z by omega) hj
    have eq : -500*s.u*B z = -(500*s.u*B z) := by grind
    have h₅ := Int.mul_le_mul_of_nonneg_left (show v.j ≤ 2*z.a by omega)
      (show 0 ≤ max (f*z.a) (-500*s.u*B z)+500*s.u*B z by omega)
    apply Int.le_of_mul_le_mul_left _ ha
    grind
  grind

def dualCost (b : Block) (s : Slice) (z : Size) :=
  up ((weights (price b s) z).limit (twice z) (capacity b z)) 2

def cost (b : Block) (s : Slice) (z : Size) :=
  let c := dualCost b s z
  if b.low=0 then c
  else if z.a < 42 then shortCost s (atoms z.a)
  else if slope s z ≤ 4500*s.l then min c (up (side s z) 500000) else c

def row (b : Block) (s : Slice) (z : Size) : Profile := ⟨z.a,0,[(0,cost b s z)]⟩

def demand (n m : Int) (b : Block) (s : Slice) : Int :=
  9000*OrchardBlend.H n + (if b.low=0 then 9*s.l*(n*(n-1)-J n)-s.u*J n
    else 9*s.l*(3*m*(n-m)-J n-(n-bonus n-4)))

def goodSize (b : Block) (s : Slice) (z : Size) : Bool :=
  let k := price b s
  (weights k z).valid k (twice z) (b.low != 0) &&
    decide (9 < z.a) && OrchardRange.valid (band b s) (row b s z)

def table (b : Block) := sizes.filter (fun z => decide (z.a ≤ b.top))
def profiles (b : Block) (s : Slice) := (table b).map (row b s)

def goodRow (b : Block) (s : Slice) : Bool :=
  decide (0 ≤ s.l ∧ s.l ≤ 550 ∧ 0 ≤ s.u ∧ 0 < s.need ∧ s.lo ≤ s.hi ∧
          (b.low=0 ∨ s.u ≤ 1000) ∧ 0 < OrchardRange.deriv (band b s)) &&
  (table b).all (goodSize b s)

def primary (m : Int) := sizes.find? (fun z => z.a == m)

def deal (b : Block) (n m : Int) (s : Slice) : Bool :=
  if b.low=0 then decide (m ≤ b.top ∧ 9000*s.need ≤ demand n m b s)
  else match primary m with
    | none => false
    | some z =>
      let k := mainPrice s
      let q := weights k z
      q.valid k z false &&
        decide (z.a = m ∧ min m ((J n-m*(n-m))/(m-9)) ≤ b.top ∧
          9000*s.need+9*(s.u*Z n m+1000*q.limit z z.d) ≤ demand n m b s)

theorem limit {b : Block} {s : Slice} {z : Size} {v : Count}
    (hs : goodRow b s = true) (hg : goodSize b s z = true) (hv : Admissible b z v) :
    score (price b s) v ≤ 2000*cost b s z := by
  obtain ⟨hg,_⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨hq,ha⟩ := Bool.and_eq_true_iff.mp hg
  have hz := of_decide_eq_true ha
  have h₀ : score (price b s) v ≤ 2000*dualCost b s z := by
    have hx := charge hq hv.1
    have ht := ceil_ge ((weights (price b s) z).limit (twice z) (capacity b z))
      (show 0 < (2:Int) by decide)
    unfold dualCost
    omega
  unfold cost
  dsimp only
  split
  · exact h₀
  rename_i hb
  have he : eligible s := by
    obtain ⟨hl,hl',hu,_,_,hu',_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp hs).1
    exact ⟨hl,hl',hu,hu'.resolve_left hb⟩
  have hp : price b s = mix s := by simp [price, mix, tax, hb]
  have hh := hv.2 hb
  split
  · rename_i h
    rw [ite_eq_left h] at hh
    rw [hp]
    exact short_charge he hh
  rename_i h
  rw [ite_eq_right h] at hh
  split
  · rename_i h'
    have hc := side_charge (by omega : 0 < z.a) he hh h'
    rw [← hp] at hc
    omega
  exact h₀

end OrchardFive
#print axioms OrchardFive.short_charge
#print axioms OrchardFive.side_charge
#print axioms OrchardFive.limit
