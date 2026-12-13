import triples.orchard_five_cost

namespace OrchardFive
open OrchardBlend (Slice Block Size Count Bounds score band charge)
open OrchardNear (numbers belongs)
open OrchardRange (Band Profile pay need)
open OrchardLosses (total total_le total_add)
open OrchardIncidence (Family Removal Bill)
open OrchardMesh (Z)
open OrchardRays (J)
set_option maxHeartbeats 22000000
set_option maxRecDepth 18000

def top (n m : Int) (b : Block) :=
  if b.low=0 then m else min m ((J n-m*(n-m))/(m-9))

/-- In the mixed case omit the first curve from the scalar calculation.
    If its adjusted count vanishes, it can be dropped from both the
    upper bound on the signed sum and the charge against pure triples. -/
def Primary {n : Int} (F : Family n) (m : Int) (b : Block)
    (R : List F.α) (v : Count) (pure : Int) : Prop :=
  if b.low=0 then F.C.Perm R ∧ v.w=0 ∧ v.j=0
  else (∃ i, F.C.Perm (i::R) ∧ F.a i=m) ∧
    (∃ z, primary m = some z ∧ Bounds z z.d false v) ∧
    2*(v.w+4*v.j)+pure ≤ 2*Z n m

/-- In each price comparison select a system reaching the mean.
    The matrix, before any removal, is the same for all prices.
    The lower bound counts signed contributions, including the cost
    of unused chains. -/
def Primal {n : Int} (F : Family n) (m : Int) (b : Block) (s : Slice) : Prop :=
  ∃ (R : List F.α) (z : F.α → Size) (v : F.α → Count) (h : Count),
    (∀ i ∈ R, z i ∈ sizes ∧ (z i).a = F.a i ∧ F.a i ≤ top n m b ∧
      Admissible b (z i) (v i)) ∧
    Primary F m b R h (total R (fun i => (v i).t)) ∧
    2*demand n m b s ≤ 9*(2*(1000*h.w-(18000+9*s.l)*h.j) +
      total R (fun i => 1000*(v i).w-(price b s).p*(v i).j+s.l*(v i).c))

theorem debit {n m : Int} {F : Family n} {b : Block} {s : Slice}
    {R : List F.α} {v : F.α → Count} {h : Count}
    (hm : b.low ≤ m) (hb : b.low=0 ∨ (18 ≤ b.low ∧ 9*b.last < b.low*b.low))
    (hu : 0 ≤ s.u) (hd : deal b n m s = true)
    (hp : Primary F m b R h (total R (fun i => (v i).t)))
    (hx : 2*demand n m b s ≤ 9*(2*(1000*h.w-(18000+9*s.l)*h.j) +
      total R (fun i => 1000*(v i).w-(price b s).p*(v i).j+s.l*(v i).c))) :
    Removal F.C R F.a b.last (band b s) ∧ top n m b ≤ b.top ∧
      2000*s.need ≤ total R (fun i => score (price b s) (v i)) := by
  have hid : total R (fun i => score (price b s) (v i)) =
      total R (fun i => 1000*(v i).w-(price b s).p*(v i).j+s.l*(v i).c) -
      tax b s * total R (fun i => (v i).t) := by
    rw [← OrchardIncidence.sum_scale,← OrchardIncidence.sum_sub]
    rfl
  unfold deal at hd
  unfold Primary at hp
  unfold top tax at *
  by_cases hz : b.low = 0
  · rw [ite_eq_left hz] at hd hp ⊢
    obtain ⟨hp,hw,hj⟩ := hp
    obtain ⟨ha,hg⟩ := of_decide_eq_true hd
    rw [ite_eq_left hz,Int.zero_mul] at hid
    rw [hw,hj,Int.mul_zero (18000+9*s.l)] at hx
    exact ⟨Or.inl ⟨hz,hp⟩,ha,by omega⟩
  rw [ite_eq_right hz] at hd hp ⊢
  obtain ⟨hi,hl⟩ := hb.resolve_left hz
  obtain ⟨⟨i,hp,he⟩,⟨z,hm',hv⟩,hg⟩ := hp
  rw [hm'] at hd
  obtain ⟨hq,hq'⟩ := Bool.and_eq_true_iff.mp hd
  obtain ⟨_,ha,hg'⟩ := of_decide_eq_true hq'
  have hc := charge hq hv
  have ht := Int.mul_le_mul_of_nonneg_left hg hu
  rw [ite_eq_right hz] at hid
  have h₀ : score (mainPrice s) h + s.u*(h.w+4*h.j) =
      1000*h.w-(18000+9*s.l)*h.j := by
    unfold score mainPrice
    dsimp only
    grind
  rw [Int.mul_add s.u (2*(h.w+4*h.j)),show s.u*(2*(h.w+4*h.j))=2*(s.u*(h.w+4*h.j)) by grind,show s.u*(2*Z n m)=2*(s.u*Z n m) by grind] at ht
  exact ⟨Or.inr ⟨hi,hl,i,hp,by change b.low ≤ F.a i; omega⟩,ha,by omega⟩

private theorem keep {α : Type} (R : List α) (p : α → Int) :
    total R p ≤ total (R.filter (fun i => decide (0 < p i))) p := by
  induction R with
  | nil => simp
  | cons i L ih =>
    rw [List.filter_cons,OrchardIncidence.cons_sum]
    split
    · rw [OrchardIncidence.cons_sum]; omega
    · rename_i h
      simp only [decide_eq_true_eq] at h
      omega

theorem bill {n m : Int} {F : Family n} {b : Block} {s : Slice}
    (hm : b.low ≤ m) (hb : b.low=0 ∨ (18 ≤ b.low ∧ 9*b.last < b.low*b.low))
    (hd : deal b n m s = true) (hs : goodRow b s = true)
    (hp : Primal F m b s) :
    Bill F.C F.a (profiles b s) b.last (band b s) := by
  obtain ⟨R,z,v,h,hh,hp,hx⟩ := hp
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hs
  have hu := (of_decide_eq_true h₁).2.2.1
  obtain ⟨hr,ht,hf⟩ := debit (v:=v) hm hb hu hd hp hx
  have hz (i : F.α) (hi : i ∈ R) : z i ∈ table b := by
    obtain ⟨hy,ha,hm,_⟩ := hh i hi
    exact List.mem_filter.mpr ⟨hy,decide_eq_true (by omega)⟩
  let p := fun i => pay (band b s) (row b s (z i))
  have hc : total R (fun i => 125*(score (price b s) (v i))) ≤ total R p := by
    apply total_le
    intro i hi
    have hg := List.all_eq_true.mp h₂ _ (hz i hi)
    have he := limit hs hg (hh i hi).2.2.2
    have hh' : p i = 2500*max 0 (100*cost b s (z i)) := by
      simp [p,row,pay]
    omega
  rw [OrchardIncidence.sum_scale] at hc
  have hk := keep R p
  let L := R.filter (fun i => decide (0 < p i))
  refine ⟨R,L,fun i => row b s (z i),hr,List.filter_sublist,?_,?_⟩
  · intro i hi
    obtain ⟨hx,hy⟩ := List.mem_filter.mp hi
    obtain ⟨_,ha,hk,_⟩ := hh i hx
    exact ⟨List.mem_map.mpr ⟨z i,hz i hx,rfl⟩,ha,Int.le_trans hk ht,of_decide_eq_true hy⟩
  · have hneed : need (band b s) b.last = 250000*s.need := by
      simp only [need,band]
      omega
    change need (band b s) b.last ≤ total L p
    unfold L
    omega

end OrchardFive
#print axioms OrchardFive.debit
#print axioms OrchardFive.bill
