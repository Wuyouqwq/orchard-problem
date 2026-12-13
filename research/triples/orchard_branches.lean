import triples.orchard_diagonal

/- Put the earlier smooth-cubic numerical alternatives in one proof.
   Geometry must still produce the relevant counts or translation.
   The theorems below keep the cutoffs and the endpoint comparisons
   inside Lean, including the choice of the uniform branch. -/
namespace OrchardSmooth
open OrchardLosses (Small)
open OrchardAugment (Cover cap omitted margin)
set_option maxHeartbeats 16000000

/-- The all-smooth loss gap, or a retained coset with the actual
    whole-set count and the deletion bound before simplification. -/
def Entire (m : Int) : Prop :=
  ∃ T : Int, m*(m-3)/6+1 < T ∧
    ((∃ x : Int, 3 < x ∧ x < m-3 ∧ (m-x)*x ≤ 3*m-8) ∨
     ∃ s r : Int, 0 ≤ s ∧ 0 ≤ r ∧ s*(m-5) ≤ 3*m-8 ∧
       2*s*(m-2*s) ≤ 3*m-8 ∧ (m-s)*r ≤ (m-s+r)*3 ∧
       6*T ≤ (m-s+r)*(m-s+r)-3*(m-s+r)+6-3*r*(m-s-5))

theorem entire (m : Int) (hm : 17 ≤ m) : ¬ Entire m := by
  rintro ⟨T,hT,⟨x,hx,hx',he⟩|⟨s,r,hs,hr,hc,hd,hh,ht⟩⟩
  · have := OrchardLosses.smooth_gap m x hm he
    omega
  have hs' := OrchardLosses.smooth_outliers m s hm (OrchardLosses.smooth_close m s hm hc).1 hd
  have hr' := OrchardLosses.smooth_holes m s r hm hs' hh
  by_cases zero : r = 0
  · subst r
    have : s = 0 ∨ s = 1 := by omega
    rcases this with h|h <;> subst s <;>
      simp only [Int.add_zero,Int.zero_mul,Int.mul_zero,Int.sub_zero] at ht
    · rw [show m*(m-3) = m*m-3*m by grind] at hT
      omega
    · rw [show (m-1)*(m-1) = m*(m-3)+m+1 by grind] at ht
      omega
  have hp := OrchardLosses.smooth_delete m s r hm hs hs' (by omega) hr'
  have eq : (m-s+r)*(m-s+r)-3*(m-s+r)+6-3*r*(m-s-5) =
      m*(m-3)+2-((2*s+r)*(m-s)+s*s-r*r-3*s-12*r-4) := by grind
  omega

/-- The uniform small-complement calculation, including its gap. -/
def Uniform (m k : Int) : Prop :=
  (∃ x : Int, 3*m < 8*x ∧ x < m-15 ∧ (m-x)*x ≤ m*(k+3)+2*k-8 ∧
     (m-x)*(x-2*k-2) ≤ 2*(m+k-4)) ∨
  (∃ s u r : Int, u = m-s ∧ 0 ≤ s ∧ s*(m-2*k-19) ≤ 2*(m+k-4) ∧ 0 ≤ r ∧
    8*(u*r) ≤ (u+r)*(3*m) ∧ r*(u-r) ≤ m*(k+3)+2*k-8-2*s*(u-s) ∧
    (2*(k+s)+r)*u-2*(k+s)*(k+s)-r*r-6*k*r-36*k-12*r-4 ≤ 0)

theorem uniform (m k : Int) (h : Small m k) : ¬ Uniform m k := by
  rintro (⟨x,hx,hx',hf,hg⟩|⟨s,u,r,hu,hs,hs',hr,ha,hf,hv⟩)
  · have := OrchardLosses.gap_small m k x h hf hg
    omega
  exact OrchardLosses.exclude_small m k s u r h hu hs hs' hr ha hf hv

theorem few {m k t d g c b p s : Int} (hm : 0 < m) (hd : d ≤ c) (hg : g ≤ b)
    (hb : 0 ≤ b) (hp : 0 ≤ p) (test : b < (p+1)*(m-t-c/m-k-1))
    (hs : s*(m-t-d/m-k-1) ≤ g) : s ≤ p := by
  have hdiv := Int.ediv_le_ediv hm hd
  have hpos : 0 ≤ m-t-c/m-k-1 := by
    by_cases h : m-t-c/m-k-1 ≤ 0
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p+1 by omega) h
      omega
    omega
  by_cases h : p+1 ≤ s
  · have ha := Int.mul_le_mul_of_nonneg_right h hpos
    have hz := Int.mul_le_mul_of_nonneg_left (show m-t-c/m-k-1 ≤ m-t-d/m-k-1 by omega)
        (show 0 ≤ s by omega)
    omega
  omega

def Density (n : Int) : Prop :=
  ∃ k d g : Int, 1 ≤ k ∧ 161 ≤ n-k ∧ ¬ Small (n-k) k ∧
    (4 ≤ k → Cover n k d g) ∧
    ((∃ x : Int, OrchardDensity.M n k < x ∧ x < n-k-8 ∧ x*(n-k-x) ≤ d ∧
      (x-2*k-2)*(n-k-x) ≤ g ∧
      (OrchardDensity.rangeOK n k x = true → OrchardDensity.Account n k x)) ∨
     (∃ s r : Int, 0 ≤ s ∧ 0 ≤ r ∧ s*(n-k-8-d/(n-k)-k-1) ≤ g ∧
      OrchardDensity.Energy (n-k-s) r (OrchardDensity.M n k) d ∧
      margin (n-k-s) (k+s) r ≤ 0))

theorem density (n : Int) (hl : 240 ≤ n) (hu : n ≤ 251) : ¬ Density n := by
  rintro ⟨k,d,g,hk,hm,hn,hc,alt⟩
  rcases OrchardDensity.classify n k d g hl hu hk hm hc with short|⟨ht,hd,hg⟩
  · exact hn short
  rcases alt with ⟨x,hx,hx',h₁,h₂,h₃⟩|⟨s,r,hs,hr,hout,hE,hmargin⟩
  · have := OrchardDensity.gap n k x ht (Int.le_trans h₁ hd) (Int.le_trans h₂ hg) h₃
    omega
  obtain ⟨_,_,_,_,h₀,hp,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
  have hsmall : s ≤ OrchardDensity.pad n k :=
    few (m := n-k) (t := 8) (k := k) (by omega) hd hg h₀
      (by unfold OrchardDensity.pad; split <;> omega) hp hout
  obtain ⟨B,e,hb,hD,ha,hl',hu'⟩ := hE.counts
  have := OrchardDensity.reinsertion n k s r ht hs hsmall hr
    ⟨B,e,hb,Int.le_trans hD hd,ha,hl',hu'⟩
  omega

def Augmented (n : Int) : Prop :=
  ∃ k d g : Int, 1 ≤ k ∧ 161 ≤ n-k ∧ ¬ Small (n-k) k ∧
    (4 ≤ k → Cover n k d g) ∧
    ((∃ x : Int, OrchardAugment.M n k < x ∧ x < n-k-OrchardAugment.omittedTail n ∧
      x*(n-k-x) ≤ d ∧ (x-2*k-2)*(n-k-x) ≤ g ∧
      (n ≤ 254 → 191 ≤ n-k → n-k ≤ 195 → 64 ≤ n-k-x → n-k-x ≤ 71 →
        OrchardSparse.Account n k x)) ∨
     (∃ s r : Int, 0 ≤ s ∧ 0 ≤ r ∧ s*(n-k-OrchardAugment.omittedTail n-d/(n-k)-k-1) ≤ g ∧
      (n-k-s)*r ≤ (n-k-s+r)*OrchardAugment.M n k ∧ margin (n-k-s) (k+s) r ≤ 0))

theorem augmented (n : Int) (hl : 252 ≤ n) (hu : n ≤ 266) : ¬ Augmented n := by
  rintro ⟨k,d,g,hk,hm,hn,hc,alt⟩
  rcases OrchardAugment.classify n k d g hl hu hk hm hc with short|⟨ht,hd,hg⟩
  · exact hn short
  rcases alt with ⟨x,hx,hx',h₁,h₂,h₃⟩|⟨s,r,hs,hr,hout,havg,hmargin⟩
  · have := OrchardAugment.gap n k x ht (Int.le_trans h₁ hd) (Int.le_trans h₂ hg) h₃
    omega
  obtain ⟨_,_,_,_,_,h₀,hp,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
  have hsmall : s ≤ 5 :=
    few (m := n-k) (t := OrchardAugment.omittedTail n) (k := k)
      (by omega) hd hg h₀ (by decide) hp hout
  have := OrchardAugment.reinsertion n k s r ht hs hsmall hr havg
  omega

/-- Keep the actual cover counts until the failure cap is obtained.
    The finite proof uses k ≤ 102 after 281. From 559 the same
    condition implies Small directly, without a finite scan. -/
def Near (n : Int) : Prop :=
  ∃ k d : Int, 1 ≤ k ∧ k ≤ OrchardNear.highest n ∧ ¬ Small (n-k) k ∧
    (4 ≤ k → ∃ S b v L : Int, max 0 (k*(n-k-k+1)) ≤ S ∧
      S ≤ (n-k)*k+OrchardNear.E n ∧ 0 ≤ v ∧
      40*(n-k)*k+45*S+360*b+36*v ≤ 45*OrchardNear.J8 n ∧
      (n-k)*(n-k-1) ≤ L+S ∧ 15*L ≤ OrchardNear.W n (n-k)*b+45*v ∧ d ≤ n-k+S) ∧
    ((∃ x : Int, 3*(n-k) < 8*x ∧ x < n-k-7 ∧ (n-k-x)*x ≤ d ∧
      (n-k-x)*(x-2*k-2) ≤ OrchardNear.E n) ∨
     (∃ s u r : Int, u = n-k-s ∧ 0 ≤ s ∧ s*(n-k-7-d/(n-k)-k-1) ≤ OrchardNear.E n ∧
      0 ≤ r ∧ 8*(u*r) ≤ (u+r)*(3*(n-k)) ∧ r*(u-r) ≤ d-2*s*(u-s) ∧
      2*u*(k+s)-2*(k+s)*(k+s)-6*u+2+r*(u-r)-6*k*r ≤ 0))

theorem near (n : Int) (hn : 267 ≤ n) : ¬ Near n := by
  rintro ⟨k,d,hk,ha,hshort,counts,alt⟩
  have hm : 161 ≤ n-k := by unfold OrchardNear.highest at ha; split at ha <;> omega
  have big : 4 ≤ k := by
    by_cases sm : k ≤ 3
    · exact False.elim (hshort (OrchardLosses.covers_small n k (Or.inl ⟨by omega,sm⟩) hk))
    omega
  obtain ⟨S,b,v,L,hS,hu,hv,hJ,hL,hM,hf⟩ := counts big
  have cover : OrchardNear.Cover n k := ⟨S,b,v,L,hS,hu,hv,hJ,hL,hM⟩
  have ok := (OrchardNear.classify n k hn hk ha (fun _ => cover)).resolve_left hshort
  have hd := OrchardNear.payment_to_D n k (n-k) S b v L d rfl hm hu hv hJ hL hM hf
  rcases alt with ⟨x,hx,hx',h₁,h₂⟩|⟨s,u,r,he,hs,hout,hr,havg,hcross,hmargin⟩
  · have := OrchardNear.gap n k (n-k) x rfl ok (by omega) (by omega) (Int.le_trans h₁ hd) h₂
    omega
  have div := Int.ediv_le_ediv (show 0 < n-k by omega) hd
  have hle := Int.mul_le_mul_of_nonneg_left
    (show n-k-7-OrchardNear.D n k/(n-k)-k-1 ≤ n-k-7-d/(n-k)-k-1 by omega) hs
  exact OrchardNear.finite_exclusion n k (n-k) s u r hk rfl ok he hs
    (Int.le_trans hle hout) hr havg (by omega) hmargin

def Other (n : Int) : Prop :=
  Entire n ∨
  (∃ k : Int, Small (n-k) k ∧ Uniform (n-k) k) ∨
  (240 ≤ n ∧ n ≤ 251 ∧ Density n) ∨
  (252 ≤ n ∧ n ≤ 266 ∧ Augmented n) ∨
  (267 ≤ n ∧ Near n)

theorem exclude (n : Int) (hn : 17 ≤ n) : ¬ Other n := by
  rintro (h|⟨k,hs,h⟩|⟨hl,hu,h⟩|⟨hl,hu,h⟩|⟨hl,h⟩)
  · exact entire n hn h
  · exact uniform _ _ hs h
  · exact density n hl hu h
  · exact augmented n hl hu h
  · exact near n hl h

end OrchardSmooth
#print axioms OrchardSmooth.entire
#print axioms OrchardSmooth.uniform
#print axioms OrchardSmooth.few
#print axioms OrchardSmooth.density
#print axioms OrchardSmooth.augmented
#print axioms OrchardSmooth.near
#print axioms OrchardSmooth.exclude
