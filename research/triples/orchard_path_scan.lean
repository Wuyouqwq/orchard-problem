import triples.orchard_path_pack
import triples.orchard_segment

namespace OrchardPath
open OrchardCurve (Local star revenue Offered Inventory Quotes funded bill)
open OrchardFan (Block Slice Batch pure cutBase valid inRange handles conflict slice)
open OrchardDeepCut (numbers belongs certify)
open OrchardIncidence (Family Matrix certificate sums)
open OrchardLosses (total)
open OrchardFibre (start top)
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000000

def Case.tariff (c : Case) : OrchardOverlap.Tariff := ⟨22,96,144,c.other⟩
def Case.U (c : Case) := min (pure c.m) (cutBase c.n c.m - c.cut.w)

def Case.short (c : Case) : Bool :=
  decide (c.length=0) || OrchardSegment.check c.n c.m (c.length+1)

def Case.good (c : Case) : Bool :=
  decide (11 ≤ c.m ∧ 15 ≤ c.m-(c.n-c.m) ∧
    (c.cut.w=0 ∨ 3*(c.n-c.m) ≤ c.m) ∧
    c.main+c.other < revenue c.n 48) &&
  certify c.n c.m (c.n-c.m) c.cut && c.tariff.valid c.n c.m

def window (n : Int) : Bool :=
  let active := blocks.filter (inRange n)
  (numbers 0 (low n)).all (fun m => active.any (handles n m)) &&
  (numbers (low n+1) (start n-1)).all (fun m =>
     cases.any (fun c => decide (c.n=n ∧ c.m=m)))

theorem coverage : (numbers 75 79).all window = true := by decide +kernel
theorem segments : cases.all Case.short = true := by decide +kernel
theorem verified : cases.all Case.good = true := by decide +kernel
theorem reserves : blocks.all funded = true := by decide +kernel
theorem certified : blocks.all valid = true := by decide +kernel

theorem enough_for {n : Int} {b : Block} {s : Slice} (hb : b ∈ blocks)
    (hn : inRange n b = true) (hs : s ∈ b.rows) :
    Offered s.price ∧ s.need ≤ revenue n s.price := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true hn
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp reserves b hb) n (belongs hl hu)) s hs)

def Small (n m : Int) : Prop :=
  ∃ (F : Family n) (stock : F.α → List Batch) (L : F.α → Int),
    Inventory F m stock L ∧
    ∀ b ∈ blocks, inRange n b = true → handles n m b = true →
      ∀ s ∈ b.rows, Quotes F stock L m b s

theorem small {n m : Int} (hw : window n = true)
    (h₀ : 0 ≤ m) (h₁ : m ≤ low n) : ¬ Small n m := by
  rintro ⟨F,stock,L,hv,h⟩
  have hr := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hw).1 m (belongs h₀ h₁)
  obtain ⟨b,hb',hm⟩ := List.any_eq_true.mp hr
  obtain ⟨hb,hn⟩ := List.mem_filter.mp hb'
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


/-- Retain the primary row and only positive secondary rows. The
    geometric interpretation supplies the class quote using c.length,
    c.A and c.S and the individual secondary charges. -/
def Case.Source (c : Case) : Prop :=
  ∃ (α β : Type) (i : α) (R : List α) (P : List β) (a cost : α → Int)
    (M : α → β → Int) (I L : Int),
    Matrix (i::R) P a M ∧ (P.length:Int)=c.n ∧ a i=c.m ∧
    Local c.n 48 (I+total R cost) ∧ 0 ≤ L ∧ L ≤ pure c.m ∧
    OrchardCurve.Cut c.n c.m L ∧
    ((c.length ≠ 0 → ¬ OrchardSegment.Pattern c.n c.m (c.length+1)) →
      Priced c.A c.S I L c.U c.main) ∧
    (∀ j ∈ R, 22 ≤ a j) ∧
    (∀ j ∈ R, a j ≤ c.n-c.m+9 → cost j ≤ c.other ∧
      (a j ≤ c.n-c.m+5 → cost j ≤ 96+144*(a j-22)))

theorem middle {c : Case} (hc : c ∈ cases) : ¬ c.Source := by
  obtain ⟨hg,ht⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified c hc)
  obtain ⟨ha,hcert⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨hm,hk,hw,hpay⟩ := of_decide_eq_true ha
  rintro ⟨α,β,i,R,P,a,cost,M,I,L,mat,hn,hi,hlocal,hl,hp,⟨W,h₀,hu,hcut⟩,hmain,hmin,hfees⟩
  have hs := star (by decide : Offered 48) hlocal
  have hsave : c.cut.w ≤ W := by
    rcases hw with hz|hd
    · omega
    exact OrchardDeepCut.from_row hm hk hcert (hcut hd)
  have hlen : c.length ≠ 0 → ¬ OrchardSegment.Pattern c.n c.m (c.length+1) := by
    intro hne
    have hz := List.all_eq_true.mp segments c hc
    exact OrchardSegment.exclude ((Bool.or_eq_true_iff.mp hz).resolve_left
      (fun h => hne (of_decide_eq_true h)))
  have h₁ := priced (hmain hlen) hl (by unfold Case.U; omega)
  have h₂ : total R cost ≤ c.other := c.tariff.bound mat hn hi ht hmin (by
    intro j hj hj'
    obtain ⟨h₃,h₄⟩ := hfees j hj hj'
    exact ⟨h₃,fun h₅ => h₄ (by unfold Case.tariff at h₅; dsimp at h₅; omega)⟩)
  omega

def Input (n : Int) : Prop :=
  ∃ m : Int, 0 ≤ m ∧ m ≤ top n ∧
    (m ≤ low n → Small n m) ∧
    (low n < m → m < start n →
        ∀ c ∈ cases, c.n=n ∧ c.m=m → c.Source) ∧
    (start n ≤ m → (OrchardFibre.frame n m).Pattern)

theorem exclude (n : Int) (hl : 75 ≤ n) (hu : n ≤ 79) : ¬ Input n := by
  rintro ⟨m,h₀,h₁,hs,hm,ha⟩
  have hw := List.all_eq_true.mp coverage n (belongs hl hu)
  by_cases hb : m ≤ low n
  · exact small hw h₀ hb (hs hb)
  by_cases he : start n ≤ m
  · exact OrchardFibre.excludeHigh hl hu (m:=m) ⟨he,h₁,ha he⟩
  have hcases := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hw).2 m
    (belongs (by omega) (by omega))
  obtain ⟨c,hc,h⟩ := List.any_eq_true.mp hcases
  exact middle hc (hm (by omega) (by omega) c hc (of_decide_eq_true h))

end OrchardPath
#print axioms OrchardPath.coverage
#print axioms OrchardPath.segments
#print axioms OrchardPath.verified
#print axioms OrchardPath.reserves
#print axioms OrchardPath.certified
#print axioms OrchardPath.small
#print axioms OrchardPath.middle
#print axioms OrchardPath.exclude
