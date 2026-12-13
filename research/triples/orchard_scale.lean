import triples.orchard_scale_checks

namespace OrchardScale
open OrchardChains (Box joined active coverX coverX_sound)
open OrchardMesh (rowOK)
open OrchardCredit (net)
open OrchardNear (belongs)
set_option maxHeartbeats 32000000
set_option maxRecDepth 64000

theorem box_checked (q : Box) (hq : q ∈ boxes) :
    (payable q = true ∧ (net q).parts.all (rowOK (net q)) = true) ∧
      joined (net q) (net q).parts 0 = true := by
  have hm := of_decide_eq_true (List.all_eq_true.mp refs_checked _ hq)
  have ht := List.all_eq_true.mp frames_checked _ hm
  have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).1 _ hq
  simp only [ne_eq,not_true_eq_false,decide_false,Bool.false_or,passes,Bool.and_eq_true] at hh
  exact hh

theorem payments_checked : boxes.all payable = true :=
  List.all_eq_true.mpr (fun q hq => (box_checked q hq).1.1)
theorem rows_checked : boxes.all (fun q => (net q).parts.all (rowOK (net q))) = true :=
  List.all_eq_true.mpr (fun q hq => (box_checked q hq).1.2)
theorem joins_checked : boxes.all (fun q => joined (net q) (net q).parts 0) = true :=
  List.all_eq_true.mpr (fun q hq => (box_checked q hq).2)

theorem place (n A x : Int) (hl : 222 ≤ n) (hu : n ≤ 260) (ha : A ≤ largest n) (hx : 33 ≤ x) (hy : x ≤ 160)
    (hs : ¬ (pivot n ≤ A ∧ x ≤ xend n)) :
    ∃ q ∈ boxes, active q (key n A) (refN n) (refN n+1) = true ∧
        q.loX ≤ x ∧ x ≤ q.hiX ∧ q.ref = refN n ∧ q.last = refN n+1 ∧ payable q = true := by
  have scan : coverX (key n A) (refN n) (refN n+1) boxes (startAt n (key n A)) = true := by
    obtain ⟨hN,hA,hL,hP,hX⟩ := of_decide_eq_true (List.all_eq_true.mp mapped n (belongs hl hu))
    have hs : startAt n (key n A) = startAt (refN n) (key n A) := by
      unfold startAt
      rw [hP,hX]
    rw [hs]
    apply List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp frames_checked _ hN)).2
    unfold key
    split
    · exact List.mem_cons_self
    · exact List.mem_cons.mpr (Or.inr (belongs (by omega) (by omega)))
  have he : startAt n (key n A) ≤ x := by
    have hp : 0 < pivot n := by unfold pivot; repeat' first | omega | split
    unfold startAt key
    split <;> split <;> omega
  obtain ⟨q,hq,h₁,h₂,h₃⟩ := coverX_sound _ _ _ _ hy boxes _ he scan
  have hh := h₁
  unfold active at hh
  have eq := of_decide_eq_true hh
  exact ⟨q,hq,h₁,h₂,h₃,by omega,by omega,List.all_eq_true.mp payments_checked q hq⟩

theorem inconsistent (q : Box) (n T c : Int) (hq : q ∈ boxes)
    (hn : q.ref ≤ n) (hi : n ≤ q.last) (hc : 0 < c) (ht : 0 ≤ T) :
    ¬ OrchardMesh.Accounts (net q) n T c := by
  intro h
  exact OrchardMesh.conflict (net q) n T c (List.all_eq_true.mp rows_checked q hq)
    hn hi hc h _ (fun _ hx => hx) 0 (List.all_eq_true.mp joins_checked q hq) (by omega)

end OrchardScale
#print axioms OrchardScale.payments_checked
#print axioms OrchardScale.rows_checked
#print axioms OrchardScale.place
#print axioms OrchardScale.inconsistent
