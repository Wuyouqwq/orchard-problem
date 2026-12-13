import triples.orchard_bridge_scan

namespace OrchardBridge
open OrchardDensity (Energy energy)
open OrchardNear (numbers belongs)
open OrchardAugment (margin)
open OrchardMesh (Z)
set_option maxHeartbeats 14000000
set_option maxRecDepth 15000

/-- An interval endpoint is the only per-size allocation input for
    this calculation. The two coordinates bound the same set of paths. -/
def Caps (m j u w : Int) : Prop :=
  ∀ s ∈ support m, j ≤ s.hi → u ≤ s.u ∧ w ≤ s.w

theorem conflict {n m j u w : Int} (hc : Caps m j u w)
    (hb : base n m j ≤ 0) (hd : due n m j u w ≤ 0)
    (xs : List Cap) (hx : xs ⊆ support m) (x : Int) (hj : x ≤ j)
    (h : chain n m xs x = true) : False := by
  induction xs generalizing x with
  | nil =>
    simp only [chain, decide_eq_true_eq] at h
    unfold base at h hb
    split at h <;> split at hb <;> omega
  | cons s xs ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_,ht⟩ := of_decide_eq_true h₁
    by_cases he : j ≤ s.hi
    · obtain ⟨hu,hw⟩ := hc s (hx List.mem_cons_self) he
      unfold due base at ht hd
      dsimp only at ht hd
      by_cases hl : m < 136
      · simp only [ite_eq_left hl] at ht hd
        omega
      · simp only [ite_eq_right hl] at ht hd
        omega
    exact ih (fun _ h' => hx (List.mem_cons_of_mem s h')) (s.hi+1) (by omega) h₂

theorem high {n m W g j v u w Y : Int} (hp : Ledger n m W g j v u w Y)
    (hc : Caps m j u w) (hh : chain n m (support m) 0 = true) :
    W < target n m := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,_,_,hj,hv,hY,hw,hu,ha⟩ := pay hp
  suffices h : base n m j ≤ 0 ∧ due n m j u w ≤ 0 from
    conflict hc h.1 h.2 (support m) (fun _ h' => h') 0 hj hh
  unfold due base L
  by_cases hl : m < 136
  · simp only [ite_eq_left hl] at ha ⊢
    omega
  · simp only [ite_eq_right hl] at ha ⊢
    omega

theorem endpoint_proof {n m s r : Int} (_hm : 115 ≤ m)
    (h₀ : 0 < M n m) (hm' : 2*M n m < m-8)
    (ht : (numbers 0 6).all (endpoints n m) = true)
    (hs : 0 ≤ s) (hs' : s ≤ 6) (hr : 0 ≤ r)
    (h : Energy (m-s) r (M n m) (retained n m s)) :
    0 < margin (m-s) (n-m+s) r := by
  obtain ⟨_,hlo,hhi⟩ := of_decide_eq_true (List.all_eq_true.mp ht s (belongs hs hs'))
  have hv : r ≤ radius n m s := by
    apply (Int.le_ediv_iff_mul_le (show 0 < 9*(m-s-M n m) by omega)).2
    have he := energy _ _ _ _ (by omega) hr h₀ h
    rw [Int.mul_comm r,Int.mul_right_comm 9]
    exact he
  let u := m-s
  let v := radius n m s
  by_cases good : 0 ≤ 2*u-2*r-3*(n-m+s)-3
  · have ha := Int.mul_nonneg hr good
    have eq : margin u (n-m+s) r = margin u (n-m+s) 0+r*(2*u-2*r-3*(n-m+s)-3) := by
      unfold margin; grind
    unfold u at *
    omega
  have ha := Int.mul_nonneg (show 0 ≤ v-r from Int.sub_nonneg.mpr hv)
    (show 0 ≤ 2*(v+r)-2*u+3*(n-m+s)+3 by unfold v; omega)
  have eq : margin u (n-m+s) r = margin u (n-m+s) v+(v-r)*(2*(v+r)-2*u+3*(n-m+s)+3) := by
    unfold margin; grind
  unfold v u at *
  omega

/-- The cover supplies counts before either a translation gap or
    the energy calculation on the retained closed coset is used. -/
def Large (n : Int) : Prop :=
  ∃ m d g W j v u w Y : Int, 115 ≤ m ∧ m < 4*(n-m)+14 ∧
    Ledger n m W g j v u w Y ∧ d ≤ m+F n m+W ∧ (Circles n → Caps m j u w) ∧
    (0 < target n m → ((∃ x : Int, M n m < x ∧ x < m-8 ∧
      x*(m-x) ≤ d ∧ (x-2*(n-m)-2)*(m-x) ≤ g) ∨
    (∃ s r : Int, 0 ≤ s ∧ 0 ≤ r ∧ s*(m-8-d/m-(n-m)-1) ≤ g ∧
      Energy (m-s) r (M n m) (d-2*s*(m-2*s)) ∧ margin (m-s) (n-m+s) r ≤ 0)))

theorem exclude_large (n : Int) (lo : 180 ≤ n) (hi : n ≤ 191) : ¬ Large n := by
  rintro ⟨m,d,g,W,j,v,u,w,Y,hm,hn,hp,hD,hc,alt⟩
  obtain ⟨h₁,h₂⟩ := checked lo hi hm hn
  have hw := high hp (hc (short lo hi)) h₁
  obtain ⟨h₀,hg,hf,_⟩ := pay hp
  have ht : 0 < target n m := by omega
  have he : scan n m = true := h₂.resolve_left (by omega)
  have ha : W < upper n m+1-m-F n m := by unfold target at hw; omega
  have hd : d ≤ upper n m := by omega
  have hg' : g ≤ omitted n m := by unfold omitted; omega
  obtain ⟨he,hx⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨he,hep⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨_,_,h₇,hM,hM'⟩ := of_decide_eq_true he
  rcases alt ht with ⟨x,hl,hu,hx₁,hx₂⟩|⟨s,r,hs,hr,hout,hE,hmargin⟩
  · have := of_decide_eq_true (List.all_eq_true.mp hx x (belongs (by omega) (by omega)))
    omega
  have hdiv := Int.ediv_le_ediv (show 0 < m by omega) hd
  have hsmall : s ≤ 6 := by
    by_cases h : 7 ≤ s
    · have hprod := Int.mul_nonneg (show 0 ≤ s-7 by omega)
        (show 0 ≤ m-8-d/m-(n-m)-1 by omega)
      rw [Int.sub_mul] at hprod
      omega
    omega
  have hE' : Energy (m-s) r (M n m) (retained n m s) := by
    obtain ⟨b,e,hb,hD,ha,hl,hu⟩ := hE.counts
    exact ⟨b,e,hb,by unfold retained; omega,ha,hl,hu⟩
  have := endpoint_proof hm hM hM' hep hs hsmall hr hE'
  omega

end OrchardBridge
#print axioms OrchardBridge.high
#print axioms OrchardBridge.exclude_large
