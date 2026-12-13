import triples.orchard_blend_data
import triples.orchard_rays

/- A price can change with the scalar interval. The incidence family
   is fixed. Use 1/500 for label rates, 1/1000 for all other prices.
   For each size, verify a nonnegative linear combination of six
   elementary inequalities before using its upper bound. -/
namespace OrchardBlend
open OrchardNear (numbers belongs bonus)
open OrchardRays (J)
open OrchardMesh (Z)
open OrchardRange (Profile Band)
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

structure Cost where
  w : Int
  p : Int
  l : Int
  u : Int

structure Count where
  w : Int
  j : Int
  c : Int
  t : Int

def score (k : Cost) (v : Count) := k.w*v.w-k.p*v.j+k.l*v.c-k.u*v.t

/-- The two bounds on w follow from the rate and the mesh excess.
    The last comparison prices mixed contacts at exterior pivots. -/
def Bounds (z : Size) (d : Int) (mixed : Bool) (v : Count) : Prop :=
  0 ≤ v.w ∧ 0 ≤ v.j ∧ 0 ≤ v.c ∧ 0 ≤ v.t ∧
  500*v.w ≤ z.r*v.j ∧ v.w ≤ 18*v.j+z.e ∧
  v.c ≤ d ∧ v.c ≤ (z.a-3)*v.j ∧
  (mixed = true → 21*v.c+(z.a-21)*(v.w-2*v.t) ≤ 21*((z.a-3)*v.j)) ∧
  v.w ≤ v.t+d

structure Dual where
  den : Int
  rate : Int
  intercept : Int
  cover : Int
  chain : Int
  endFee : Int
  pure : Int

def Dual.valid (q : Dual) (k : Cost) (z : Size) (mix : Bool) : Bool :=
  decide (0 < q.den ∧ 0 ≤ q.rate ∧ 0 ≤ q.intercept ∧ 0 ≤ q.cover ∧
    0 ≤ q.chain ∧ 0 ≤ q.endFee ∧ 0 ≤ q.pure ∧ (mix = true ∨ q.endFee=0) ∧
    q.den*k.w ≤ 500*q.rate+q.intercept+q.endFee*(z.a-21)+q.pure ∧
    q.rate*z.r+18*q.intercept+(q.chain+21*q.endFee)*(z.a-3) ≤ q.den*k.p ∧
    q.den*k.l ≤ q.cover+q.chain+21*q.endFee ∧
    2*(q.endFee*(z.a-21))+q.pure ≤ q.den*k.u)

def Dual.limit (q : Dual) (z : Size) (d : Int) : Int :=
  -((-(q.intercept*z.e+(q.cover+q.pure)*d))/(1000*q.den))

theorem charge {q : Dual} {k : Cost} {z : Size} {mix : Bool} {v : Count} {d : Int}
    (hq : q.valid k z mix = true) (hv : Bounds z d mix v) :
    score k v ≤ 1000*q.limit z d := by
  obtain ⟨hd,ha,hb,hc,hh,he,hf,hm,h₁,h₂,h₃,h₄⟩ := of_decide_eq_true hq
  obtain ⟨hw,hj,hv',ht,hr,hi,hc',hh',he',hf'⟩ := hv
  have u₁ := Int.mul_le_mul_of_nonneg_right h₁ hw
  have u₂ := Int.mul_le_mul_of_nonneg_right h₂ hj
  have u₃ := Int.mul_le_mul_of_nonneg_right h₃ hv'
  have u₄ := Int.mul_le_mul_of_nonneg_right h₄ ht
  have v₁ := Int.mul_le_mul_of_nonneg_left hr ha
  have v₂ := Int.mul_le_mul_of_nonneg_left hi hb
  have v₃ := Int.mul_le_mul_of_nonneg_left hc' hc
  have v₄ := Int.mul_le_mul_of_nonneg_left hh' hh
  have v₅ : q.endFee*(21*v.c+(z.a-21)*(v.w-2*v.t)) ≤
      q.endFee*(21*((z.a-3)*v.j)) := by
    rcases hm with hm|hm
    · exact Int.mul_le_mul_of_nonneg_left (he' hm) he
    · simp [hm]
  have v₆ := Int.mul_le_mul_of_nonneg_left hf' hf
  have sum : q.den*score k v ≤ q.intercept*z.e+(q.cover+q.pure)*d := by
    unfold score
    grind
  have hceil := Int.ediv_mul_le (-(q.intercept*z.e+(q.cover+q.pure)*d))
    (show 1000*q.den ≠ 0 by omega)
  apply Int.le_of_mul_le_mul_left _ hd
  have h' : q.den*(1000*q.limit z d) =
      -((-(q.intercept*z.e+(q.cover+q.pure)*d))/(1000*q.den)*(1000*q.den)) := by
    unfold Dual.limit; grind
  omega

def tax (b : Block) (s : Slice) := if b.low=0 then 0 else s.u

def price (b : Block) (s : Slice) : Cost :=
  ⟨1000,18000+10*s.l+(if b.low=0 then s.u else 0),s.l,tax b s⟩

def mainPrice (s : Slice) : Cost := ⟨1000-s.u,18000+10*s.l+4*s.u,0,0⟩

def capacity (b : Block) (z : Size) := if b.low=0 then z.d else 27*(z.a-9)

/-- The inequalities certified by Dual.valid are the only requirements
    on these choices. No property of the price search is assumed. -/
def weights (k : Cost) (z : Size) : Dual :=
  let g := k.w*z.r-500*k.p
  if g ≤ 0 then
    let f := min k.l ((-g)/(500*(z.a-3)))
    let v := 10500*(z.a-3)-(z.a-21)*z.r
    let h := if 0 < v then min k.l (min ((21*k.u)/(2*(z.a-21))) ((-21*g)/v)) else 0
    if f < h then
      ⟨10500,21*k.w-h*(z.a-21),0,10500*(k.l-h),0,500*h,0⟩
    else ⟨500,k.w,0,500*(k.l-f),500*f,0,0⟩
  else if g ≤ k.u*z.r then
    ⟨z.r,k.p,0,k.l*z.r,0,0,g⟩
  else
    let t := z.r-9000
    ⟨t,k.p-18*(k.w-k.u),g-k.u*z.r,k.l*t,0,0,k.u*t⟩

def cost (b : Block) (s : Slice) (z : Size) :=
  (weights (price b s) z).limit z (capacity b z)

def row (b : Block) (s : Slice) (z : Size) : Profile :=
  ⟨z.a,0,[(0,cost b s z)]⟩

/-- With price zero the existing scalar proof reads one vertex of
    integer height per size. The reserve simply sets the demand. -/
def band (b : Block) (s : Slice) : Band :=
  ⟨b.last,b.last,b.low,b.high,0,b.top,s.lo,s.hi,0,
    b.last*b.last-45*b.last+266-s.need⟩

def H (n : Int) := n*n-174*n+1268+173*bonus n

/-- 9000 times the Euler demand after adding the covered directions.
    The tax for pure triples has not been subtracted yet. -/
def demand (n m : Int) (b : Block) (s : Slice) : Int :=
  let f := n-bonus n-4
  9000*H n+(if b.low=0 then
    s.l*(9*n*(n-1)-10*J n+2*f)-s.u*J n else
    s.l*(27*(m*(n-m)-f)-10*(J n-2*f)))

def goodSize (b : Block) (s : Slice) (z : Size) : Bool :=
  let k := price b s
  (weights k z).valid k z (b.low != 0) &&
    decide (9 < z.a) && OrchardRange.valid (band b s) (row b s z)

def table (b : Block) := sizes.filter (fun z => decide (z.a ≤ b.top))
def profiles (b : Block) (s : Slice) := (table b).map (row b s)

def goodRow (b : Block) (s : Slice) : Bool :=
  decide (0 ≤ s.l ∧ s.l ≤ 475 ∧ 0 ≤ s.u ∧ 0 < s.need ∧ s.lo ≤ s.hi ∧
          0 < OrchardRange.deriv (band b s)) &&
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

end OrchardBlend
#print axioms OrchardBlend.charge
