import triples.orchard_deep_cut_scan
import triples.orchard_pencil_rank

/- Finite arithmetic for the large-cubic alternative at 75 through 89.
   See fibres-80.md and fibres-75.md for the geometric and character-sum inputs. -/
namespace OrchardFibre
open OrchardDeepCut (f numbers belongs)
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

def top (n : Int) := max 69 ((4*n+13)/5)
def last (n : Int) :=
  if n=80 then 62 else if n=81 then 66 else if n=82 then 65 else
  if n=83 then 67 else if n=85 then 69 else top n

/-- The character bound is r/3. The loss gap is (M,H). -/
structure Frame where
  n : Int
  m : Int
  r : Int
  b : Int
  M : Int
  H : Int

def start (n : Int) : Int :=
  if n=75 then 61 else
  if n=76 then 60 else if n=77 ∨ n=78 then 62 else if n=79 then 64 else last n+1

def frame (n m : Int) : Frame :=
  let r : Int × Int :=
    if 80 ≤ n then (if m=63 then (104,24) else (109,25))
    else if n=76 ∧ m=60 then (97,24)
    else if n=77 ∧ m=62 then (109,27)
    else if n=79 ∧ m=64 then (109,25)
    else (104,24)
  ⟨n,m,r.1,r.2,2*(n-m)+8,m-6⟩

namespace Frame
variable (w : Frame)
def k := w.n-w.m
def c := w.k+1
def ep : Int := if w.n%2=0 then 1 else 0
def G := 2*f w.n-w.ep*w.k
def D := w.c*w.m+w.G-w.m%2*w.k
def parity (x : Int) := x+(x-w.ep)%2
def a := w.m-w.M
def d := w.b+1-w.c
def sMax := (w.G-w.m*w.ep)/(w.parity w.d-w.ep)

/-- The cheaper test uses only b. The second also bounds the
    circular distance between the two extreme points. -/
def arc : Prop :=
  let v := w.c+w.ep
  let z := v+2*((w.G-w.m*w.ep)/w.a)
  let R := w.r*w.r
  18*w.b*w.b < R ∨
    (3*w.b < w.r ∧ 9*(v*v+z*z) < R ∧
      (18*w.b*w.b+9*v*z-R)^2 < (R-9*v*v)*(R-9*z*z))

instance : Decidable w.arc := by unfold arc; dsimp; infer_instance

/-- A remote translation needs an extra defect at a doubly
    incident omitted point only if 2s ≥ a. Charge one pivot too. -/
def midpoint (s : Int) : Prop :=
  let t := min w.b (w.c+w.G-s*w.parity w.d-(w.m-s-1)*w.ep)
  2*s < w.a ∨ 9*(t*t+(w.b+1)*(w.b+1)) < w.r*w.r

instance (s : Int) : Decidable (w.midpoint s) := by
  unfold midpoint; dsimp; infer_instance

def gap (x : Int) : Bool := decide (w.G < (x-2*w.c)*(w.m-x))

/-- A large displacement without an internal pair would require
    j = 2a-3s or more rows with at least d+1 internal defects. -/
def remote (s : Int) : Bool :=
  let j := 2*w.a-3*s
  decide ((s < 2 ∨ f w.n < s*(w.m-2*s-w.k)) ∧ w.midpoint s) &&
    decide (2*s < w.a ∨ (0 < j ∧
      w.G < j*w.parity (w.d+1)+(s-j)*w.parity w.d+(w.m-s)*w.ep))

def lower (y : Int) := (w.k+y)*(w.m-y-(w.k+y)+1)-f w.n
def upper (y : Int) := w.k*(w.m-y-(w.m-y)%2)

def allowance := if w.n < 80 then 87 else (90 : Int)

/-- Count the first mark on each nonempty interval. Even two
    marked tangencies leave at least one additional grid site. -/
def Projection (h T : Int) : Prop :=
  if w.n < 80 then
    ∃ (L : List Int) (r : Int), r ≤ 3*w.k ∧ T ≤ (L.length:Int)+r ∧
      2*OrchardLosses.total L id+r ≤ w.k*h ∧ OrchardPencil.Bins L (3*w.k) 5
  else OrchardPencil.Grid h w.k 5 T

theorem project {h T : Int} (hg : w.Projection h T) :
    10*T ≤ w.k*h+w.allowance*w.k := by
  unfold Projection at hg
  unfold allowance
  split at hg <;> rename_i hn
  · rw [ite_eq_left hn]
    obtain ⟨L,r,hr,ht,hl,hb⟩ := hg
    have := OrchardPencil.rank_sum hb (by decide)
    omega
  rw [ite_eq_right hn]
  have := OrchardPencil.grid hg (by decide)
  grind

/-- H0 is the lower bound for the group order multiplied by k.
    The third term in g comes from counting cross defects. -/
def spectral (y B : Int) : Bool :=
  let u := w.m-y
  let H0 := 5*B-w.allowance*w.k
  let g := min (2*(B-w.lower y))
      (min (2*f w.n-w.ep*(w.k+y)) (2*f w.n-2*(y*(w.m-2*y-w.k))))
  decide (u*w.k < H0 ∧ 0 ≤ g ∧
    3*(u+B+g)*H0 ≤ (3*u-w.r)*u*(H0-u*w.k))

def setup : Bool :=
  decide (1 ≤ w.k ∧ 59 ≤ w.m-1 ∧ w.c ≤ w.b ∧ 2*w.b < w.H ∧
    0 < w.r ∧ w.r < 3*(w.m-1) ∧
    w.arc ∧
    2 < w.a ∧ w.M < w.H ∧ w.H ≤ w.m ∧
    w.ep < w.parity w.d ∧ 0 ≤ w.sMax ∧ 2*w.sMax < w.m ∧
    w.D < (w.m-w.sMax)*(w.m-2*w.sMax)) &&
  (numbers (w.M+1) (w.H-1)).all w.gap &&
  (numbers 0 w.sMax).all w.remote &&
  (numbers 0 1).all (fun y =>
    decide (0 < w.lower y ∧ w.lower y ≤ w.upper y) &&
    (numbers (w.lower y) (w.upper y)).all (w.spectral y))

/-- The selected smooth subgroup contains u=m-y originals. X is
    the number of cross defects, g counts both orders of defects
    inside those u points, D' counts their completion failures. -/
structure Marked (y h B D' : Int) : Prop where
  range : 0 ≤ y ∧ y ≤ 1
  cap : B ≤ w.upper y
  grid : ∃ T : Int, B=2*T ∧ w.Projection h T
  defects : ∃ X g : Int, 0 ≤ g ∧
    g+2*X ≤ 2*f w.n ∧ g+w.ep*(w.k+y) ≤ 2*f w.n ∧
    y*(w.m-2*y-w.k) ≤ X ∧
    (w.m-y)*(w.k+y) ≤ B+(w.k+y)*(w.k+y-1)+X ∧
    D' ≤ w.m-y+B+g

def Spectrum : Prop :=
  ∀ y h B D' : Int, w.Marked y h B D' →
    w.m-y < h ∧ 3*D'*h ≤ (3*(w.m-y)-w.r)*(w.m-y)*(h-(w.m-y))

/-- Compare a rational lower bound H0/k for the group order with
    the actual order h. No enumeration or upper bound on h is needed. -/
theorem transfer {u k h H0 P D' C : Int} (hu : 0 < u) (hk : 0 < k)
    (hp : 0 ≤ P) (h₁ : u*k < H0) (h₂ : H0 ≤ h*k) (hd : D' ≤ C)
    (hs : 3*C*H0 ≤ P*(H0-u*k)) : u < h ∧ 3*D'*h ≤ P*(h-u) := by
  have h₀ := Int.lt_trans (Int.mul_pos hu hk) h₁
  have h₃ := Int.mul_nonneg hp (Int.le_of_lt (Int.mul_pos hu hk))
  have h₄ := Int.mul_le_mul_of_nonneg_right hd (Int.le_of_lt h₀)
  have ha : 0 ≤ P-3*D' := by
    apply Int.nonneg_of_mul_nonneg_left _ h₀
    grind
  have hb := Int.mul_nonneg ha (Int.sub_nonneg.mpr h₂)
  refine ⟨Int.lt_of_mul_lt_mul_right (Int.lt_of_lt_of_le h₁ h₂) (by omega), ?_⟩
  apply Int.le_of_mul_le_mul_right _ hk
  grind

theorem spectrum (hs : w.setup = true) : w.Spectrum := by
  intro y h B D' hm
  obtain ⟨⟨hy,hy'⟩,hcap,⟨T,hB,hg⟩,⟨X,g,hg₀,hg₁,hg₂,hx,hd,hD⟩⟩ := hm
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hs
  have hw := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1
  obtain ⟨hk,hu,_,_,_,hr,_⟩ := hw
  have hl : w.lower y+f w.n ≤ B+X := by
    unfold lower
    grind
  have hlb : w.lower y ≤ B := by omega
  have hz := List.all_eq_true.mp hb y (belongs hy hy')
  have hsp := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hz).2 B (belongs hlb hcap)
  obtain ⟨h₁,_,h₂⟩ := of_decide_eq_true hsp
  have hv : 5*B-w.allowance*w.k ≤ h*w.k := by
    have := w.project hg
    rw [hB]
    grind
  exact transfer (by omega) hk (Int.mul_nonneg (by omega) (by omega)) h₁ hv (by omega) h₂

def Ready : Prop :=
  1 ≤ w.k ∧ 59 ≤ w.m-1 ∧ w.c ≤ w.b ∧ 2*w.b < w.H ∧
    0 < w.r ∧ w.r < 3*(w.m-1) ∧
    w.arc ∧
    2 < w.a ∧ w.M < w.H ∧ w.H ≤ w.m ∧
    0 ≤ w.sMax ∧ 2*w.sMax < w.m ∧ w.D < (w.m-w.sMax)*(w.m-2*w.sMax) ∧
    (∀ x : Int, (x-2*w.c)*(w.m-x) ≤ w.G → x ≤ w.M ∨ w.H ≤ x) ∧
    (∀ s : Int, s*w.parity w.d+(w.m-s)*w.ep ≤ w.G → s ≤ w.sMax) ∧
    (∀ y : Int, 2 ≤ y → y ≤ w.sMax → f w.n < y*(w.m-2*y-w.k)) ∧
    (∀ s : Int, 0 ≤ s → s ≤ w.sMax → w.midpoint s) ∧
    (∀ s j : Int, 0 ≤ s → s ≤ w.sMax → j ≤ s →
      j*w.parity (w.d+1)+(s-j)*w.parity w.d+(w.m-s)*w.ep ≤ w.G →
      3*s+j < 2*w.a) ∧ w.Spectrum

theorem ready (hs : w.setup = true) : w.Ready := by
  have hsp := w.spectrum hs
  obtain ⟨ha,_⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨hb,hi⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨hw,hg⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨hk,hu,hb',hh,hr,hr',hb'',ha',hM,hH,hd,h₀,h₁,hD⟩ := of_decide_eq_true hw
  refine ⟨hk,hu,hb',hh,hr,hr',hb'',ha',hM,hH,h₀,h₁,hD,?_,?_,?_,?_,?_,hsp⟩
  · intro x hx
    by_cases hlo : x ≤ w.M
    · exact Or.inl hlo
    by_cases hhi : w.H ≤ x
    · exact Or.inr hhi
    have := of_decide_eq_true (List.all_eq_true.mp hg x (belongs (by omega) (by omega)))
    omega
  · intro s h
    apply (Int.le_ediv_iff_mul_le (Int.sub_pos_of_lt hd)).2
    grind
  · intro y hy hy'
    have hh := List.all_eq_true.mp hi y (belongs (by omega) hy')
    have := (of_decide_eq_true (Bool.and_eq_true_iff.mp hh).1).1
    omega
  · intro s hs hs'
    have hh := List.all_eq_true.mp hi s (belongs hs hs')
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp hh).1).2
  intro s j hs₀ hs₁ hj hj'
  have hx := List.all_eq_true.mp hi s (belongs hs₀ hs₁)
  have hh := of_decide_eq_true (Bool.and_eq_true_iff.mp hx).2
  rcases hh with hh|⟨_,hh⟩
  · omega
  by_cases he : 3*s+j < 2*w.a
  · exact he
  have hp : 0 ≤ w.parity (w.d+1)-w.parity w.d := by unfold parity; omega
  have := Int.mul_nonneg (show 0 ≤ j-(2*w.a-3*s) by omega) hp
  grind

end Frame
end OrchardFibre
#print axioms OrchardFibre.Frame.project
#print axioms OrchardFibre.Frame.transfer
#print axioms OrchardFibre.Frame.spectrum
#print axioms OrchardFibre.Frame.ready
