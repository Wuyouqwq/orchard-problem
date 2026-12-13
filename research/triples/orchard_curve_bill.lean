import triples.orchard_curve_scan
import triples.orchard_curve_pack

namespace OrchardCurve
open OrchardIncidence (Family Bill certificate sums cons_sum)
open OrchardLosses (total total_perm)
open OrchardDeepCut (f)
open OrchardFibre (last)
open OrchardFan (Block Slice Batch Legal pure cutBase
  inRange handles goodRow band profiles assemble conflict slice)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

def high (p : Int) := 12*p-16

/-- e is the total defect count, x the ordinary count and a the
    contribution from high lines. R is the amount on reducible pieces,
    measured in sixteenths. Clear the denominator of each rate before
    using either local inequality. -/
def Local (n p I : Int) : Prop :=
  ∃ e t x a b y R : Int, e ≤ f n ∧ e=x+a ∧ 6*t=n*(n-1)-2*e ∧
    96*t*(rates p).den ≤ (I+R+high p*y)*(rates p).den+
      (rates p).x*x+4*(rates p).e*(x-3-b) ∧
    (R+high p*y)*(rates p).den ≤ combined p*a+4*(rates p).e*b

theorem star {n p I : Int} (hp : Offered p) (h : Local n p I) : revenue n p ≤ I := by
  obtain ⟨e,t,x,a,b,y,R,he,ha,ht,hi,hr⟩ := h
  obtain ⟨hd,_,hc⟩ := hp
  apply Int.ediv_le_of_le_mul hd
  have := Int.mul_le_mul_of_nonneg_left he (Int.le_of_lt hc)
  have eq : I*(rates p).den-numerator n p =
      ((I+R+high p*y)*(rates p).den+(rates p).x*x+4*(rates p).e*(x-3-b)
        -96*t*(rates p).den)
      +(combined p*a+4*(rates p).e*b-(R+high p*y)*(rates p).den)
      +((32*(rates p).den+combined p)*f n-(32*(rates p).den+combined p)*e) := by
    unfold numerator combined
    grind
  omega

def allowed (n m : Int) := min (pure m) (cutBase n m - (saving n m).w)

def Cut (n m L : Int) : Prop :=
  ∃ W : Int, 0 ≤ W ∧ L ≤ cutBase n m-W ∧
    (3*(n-m) ≤ m → OrchardDeepCut.Input n m (n-m) W)

theorem afterCut {n m L : Int} (hL : L ≤ pure m) (h : Cut n m L) :
    L ≤ allowed n m := by
  obtain ⟨W,hw,hb,hi⟩ := h
  have := savings_bound (n:=n) (m:=m) hw hi
  unfold allowed
  omega

variable {n m : Int} {F : Family n}

/-- One family and the same pieces at every price. For the primary
    batch use the full loss input, including its translation alternatives. -/
structure Inventory (F : Family n) (m : Int)
    (stock : F.α → List Batch) (L : F.α → Int) : Prop where
  size : ∀ i ∈ F.C, F.a i ≤ m
  pureLines : ∀ i ∈ F.C, L i ≤ pure (F.a i)
  legal : ∀ i ∈ F.C, ∀ b ∈ stock i, Legal b (L i)
  counts : ∀ p : Int, Offered p →
    Local n p (total F.C (fun i => income (stock i) p))

def Quotes (F : Family n) (stock : F.α → List Batch) (L : F.α → Int)
    (m : Int) (b : Block) (s : Slice) : Prop :=
  ∃ (R : List F.α) (z : F.α → Int × Int),
    ((b.low=0 ∧ F.C.Perm R) ∨
      (b.low≠0 ∧ ∃ i, F.C.Perm (i::R) ∧ F.a i=m ∧ Cut n m (L i) ∧
        Limit (stock i) (allowed n m) s.price (revenue n s.price-s.need))) ∧
    ∀ i ∈ R, (z i).1=F.a i ∧ ((z i).2=0 ∨ z i ∈ s.rates) ∧
      Limit (stock i) (pure (F.a i)) s.price (z i).2

def Input (n : Int) : Prop :=
  ∃ (m : Int) (F : Family n) (stock : F.α → List Batch) (L : F.α → Int),
    0 ≤ m ∧ m ≤ last n ∧ Inventory F m stock L ∧
    ∀ b ∈ blocks, inRange n b = true → handles n m b = true →
      ∀ s ∈ b.rows, Quotes F stock L m b s


variable {stock : F.α → List Batch} {L : F.α → Int} {b : Block} {s : Slice}

theorem bill (fund : Offered s.price ∧ s.need ≤ revenue n s.price)
    (hv : Inventory F m stock L)
    (hm : handles n m b = true)
    (hb : b.low=0 ∨ (18 ≤ b.low ∧ 9*b.last < b.low*b.low))
    (hq : Quotes F stock L m b s) :
    Bill F.C F.a (profiles s) b.last (band b s) := by
  obtain ⟨hp,hd⟩ := fund
  have hx := star hp (hv.counts _ hp)
  obtain ⟨R,z,hr,hz⟩ := hq
  apply assemble (amount:=fun i => income (stock i) s.price) hv.size hm hb
  have hh : ∀ i ∈ R, i ∈ F.C := by
    rcases hr with ⟨_,hp⟩|⟨_,j,hp,_⟩
    · exact fun i hi => hp.mem_iff.mpr hi
    · exact fun i hi => hp.mem_iff.mpr (List.mem_cons_of_mem j hi)
  refine ⟨R,z,?_,?_,?_⟩
  · exact hr.imp_right (fun ⟨h,i,hp,hi,_⟩ => ⟨h,i,hp,hi⟩)
  · rcases hr with ⟨_,hp⟩|⟨_,i,hp,hi,hcut,hq⟩
    · rw [total_perm hp] at hx; omega
    have hic := hp.mem_iff.mpr List.mem_cons_self
    have hu := hv.pureLines i hic
    rw [hi] at hu
    have hc := bound (hv.legal i hic) (afterCut hu hcut) hq
    rw [total_perm hp,cons_sum] at hx
    omega
  · intro i hi
    obtain ⟨ha,hrate,hu⟩ := hz i hi
    exact ⟨ha,hrate,bound (hv.legal i (hh i hi)) (hv.pureLines i (hh i hi)) hu⟩

theorem exclude (n : Int) (hl : first ≤ n) (hu : n ≤ 89) : ¬ Input n := by
  rintro ⟨m,F,stock,L,h₀,h₁,hv,h⟩
  obtain ⟨b,hb,hn,hm⟩ := locate hl hu h₀ h₁
  obtain ⟨ha,hj⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp certified b hb)
  obtain ⟨hh,hr⟩ := Bool.and_eq_true_iff.mp ha
  have hlow := of_decide_eq_true hh
  obtain ⟨_,he⟩ := of_decide_eq_true hn
  obtain ⟨w,c,T,hc⟩ := certificate F.matrix F.large (Int.le_trans F.size he)
  apply conflict (b:=b) (T:=T) hc.scale _ b.rows (fun _ hi => hi) 0 hj
  · rw [Int.zero_mul]; exact hc.nn
  intro s hs
  have hrow := List.all_eq_true.mp hr s hs
  exact ⟨slice hlow hrow, sums hc
    (bill (enough_for hb hn hs) hv hm hlow (h b hb hn hm s hs))⟩

end OrchardCurve
#print axioms OrchardCurve.star
#print axioms OrchardCurve.afterCut
#print axioms OrchardCurve.bill
#print axioms OrchardCurve.exclude
