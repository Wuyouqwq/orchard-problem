import triples.orchard_hundred

namespace OrchardHundred
open OrchardNear (numbers belongs E)
open OrchardAugment (margin)
open OrchardLosses (Small)
open OrchardDensity (Energy energy)
open OrchardSupport (U)
open OrchardWindow (Classes)
open OrchardRays (Ledger payment)
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

theorem endpoint_proof {n m s r : Int} (_hm : 148 ≤ m)
    (h₀ : 0 < M m) (hm' : 2*M m < m-8)
    (ht : (numbers 0 6).all (endpoints n m) = true)
    (hs : 0 ≤ s) (hs' : s ≤ 6) (hr : 0 ≤ r)
    (h : Energy (m-s) r (M m) (retained m s)) :
    0 < margin (m-s) (n-m+s) r := by
  obtain ⟨_,hlo,hhi⟩ := of_decide_eq_true (List.all_eq_true.mp ht s (belongs hs hs'))
  have hv : r ≤ rad m s := by
    apply (Int.le_ediv_iff_mul_le (show 0 < 9*(m-s-M m) by omega)).2
    have he := energy _ _ _ _ (by omega) hr h₀ h
    rw [Int.mul_comm r,Int.mul_right_comm 9]
    exact he
  let u := m-s
  let v := rad m s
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

def Cover (n m d g : Int) : Prop :=
  ∃ W j v L u : Int, Ledger n m W g j v L u ∧
    d ≤ m+U n m-E n/2+W ∧ (Short n → Classes (pad m) j u true)

theorem bounds {n m d g : Int} (hl : 192 ≤ n) (hu : n ≤ 203) (hm : 125 ≤ m)
    (hk : 1 ≤ n-m) (hn : ¬ Small m (n-m)) (hc : Cover n m d g) :
    d ≤ upper m ∧ g ≤ omitted n m ∧ scan n m = true := by
  obtain ⟨W,j,v,L,u,h,hd,hc⟩ := hc
  obtain ⟨hcheck,hscan⟩ := checked hl hu hm hk hn
  obtain ⟨g',z,O,D,B₀,l,p,q,a,b,t,Y,hg,hg',hz,hO,hD,he,hW,_⟩ := id h
  have hw : W < target n m := by
    apply Classical.byContradiction
    intro hh
    obtain ⟨_,hv,hk',hc'⟩ := payment h hm hk hu (Int.le_of_not_gt hh)
    have hj : j ≤ B n m := by unfold B; omega
    have ht := use_classes hcheck (hc (short hl hu)) hj
    unfold budget at ht
    omega
  have ht : W < upper m+1-m-U n m+E n/2 := by
    unfold target at hw
    split at hw <;> omega
  exact ⟨by omega, by unfold omitted; omega, hscan.resolve_left (by omega)⟩

/-- The only alternatives left by the geometry are an intermediate
    translation or the energy and deletion bounds on a retained coset. -/
def Large (n : Int) : Prop :=
  ∃ m d g : Int, 1 ≤ n-m ∧ 125 ≤ m ∧ ¬ Small m (n-m) ∧ Cover n m d g ∧
    (148 ≤ m → n-m ≤ 45 → ((∃ x : Int, M m < x ∧ x < m-8 ∧
      x*(m-x) ≤ d ∧ (x-2*(n-m)-2)*(m-x) ≤ g) ∨
    (∃ s r : Int, 0 ≤ s ∧ 0 ≤ r ∧ s*(m-8-d/m-(n-m)-1) ≤ g ∧
      Energy (m-s) r (M m) (d-2*s*(m-2*s)) ∧ margin (m-s) (n-m+s) r ≤ 0)))

theorem exclude_large (n : Int) (lo : 192 ≤ n) (hi : n ≤ 203) : ¬ Large n := by
  rintro ⟨m,d,g,hk,hm,hn,hc,alt⟩
  obtain ⟨hd,hg,ht⟩ := bounds lo hi hm hk hn hc
  obtain ⟨ht,he⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨ht,hep⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨h₀,h₁,_,_,h₇,hM,hM'⟩ := of_decide_eq_true ht
  rcases alt h₀ h₁ with ⟨x,hx,hx',h₂,h₃⟩|⟨s,r,hs,hr,hout,hE,hmargin⟩
  · have := of_decide_eq_true (List.all_eq_true.mp he x (belongs (by omega) (by omega)))
    omega
  have hdiv := Int.ediv_le_ediv (show 0 < m by omega) hd
  have hsmall : s ≤ 6 := by
    by_cases high : 7 ≤ s
    · have hprod := Int.mul_nonneg (show 0 ≤ s-7 by omega)
        (show 0 ≤ m-8-d/m-(n-m)-1 by omega)
      rw [Int.sub_mul] at hprod
      omega
    omega
  have hE' : Energy (m-s) r (M m) (retained m s) := by
    obtain ⟨b,e,hb,hD,ha,hl,hu⟩ := hE.counts
    exact ⟨b,e,hb,by unfold retained; omega,ha,hl,hu⟩
  have := endpoint_proof h₀ hM hM' hep hs hsmall hr hE'
  omega

end OrchardHundred
#print axioms OrchardHundred.bounds
#print axioms OrchardHundred.exclude_large
