import triples.orchard_density

/- Keep the off-diagonal failures in both rectangles, and price
   the remaining cross pairs before eliminating the nontriples. -/
namespace OrchardDiagonal
open OrchardNear (numbers belongs bonus E)
open OrchardAugment (W bound minimum cap omitted margin eliminate Cover)
open OrchardLosses (Small covers_small miss rect union_bound row)
open OrchardDensity (Parts isolate both Energy energy)
set_option maxHeartbeats 42000000
set_option maxRecDepth 18000

/-- A diagonal can consume one place in each of the two row quotas.
    This removes at most twice the overlap, even on a small set. -/
theorem off_diagonal {α : Type} [DecidableEq α] (A : List α)
    (c : α → α → α) (τ : α → α)
    (ha : A.Nodup) (hc : ∀ x y z, c x y = c x z → y = z)
    (hs : ∀ x y, c x y = c y x) (ht : ∀ x y, c x (c (τ x) y) = τ y)
    (hτ : ∀ x y, τ x = τ y → x = y) :
    let x := row (fun y => !decide (τ y ∈ A)) A
    (x-2)*(A.length-x) ≤ rect (fun p q => miss A c p q && decide (p ≠ q)) A A := by
  let g := fun p q => miss A c p q && decide (p ≠ q)
  have hg : ∀ p q, g p q = g q p := by
    intro p q
    simp only [g, miss, hs p q, ne_comm (a := p) (b := q)]
  have hq : ∀ p ∈ A, row (fun q => miss A c p q && !g p q) A ≤ 0+1 := by
    intro p _
    let keep := fun q => miss A c p q && !g p q
    have sub : A.filter keep ⊆ [p] := by
      intro q h
      have h' := (List.mem_filter.mp h).2
      by_cases eq : p = q
      · simp [eq]
      simp [keep,g,eq] at h'
    have nd : (A.filter keep).Nodup := List.Nodup.sublist List.filter_sublist ha
    have len := nd.length_le_of_subset sub
    rw [List.length_singleton] at len
    change ((A.filter keep).length : Int) ≤ 0+1
    omega
  have h := (union_bound A c τ ha hc hs ht hτ g hg 0 hq).2
  dsimp only
  rw [Int.mul_comm]
  simpa only [Int.mul_zero, Int.sub_zero] using h

/-- At most 78 places on each full orbit. Single users give a
    bipartite graph. Each double user loses its loop and any of its
    six close positions which are occupied. -/
def pairs (s w : Int) := s*s-((s-w)*(s-w)+1)/2-w-w*max 0 (s-72)
theorem pairs_checked : (numbers 0 78).all (fun s =>
    (numbers 0 s).all (fun w =>
      decide (134*pairs s w ≤ 5904*(s+w)))) = true := by decide +kernel

theorem pair_rate (u r s w j : Int) (hw : 0 ≤ w) (hws : w ≤ s) (hs : s ≤ 78)
    (hj : r+s+w ≤ j) (hr : u ≤ 216*r) (hp : u ≤ 3*pairs s w) : u ≤ 82*j := by
  have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    pairs_checked s (belongs (by omega) hs)) w (belongs hw hws))
  omega

/-- A translation touching either of two orbits, at least one of
    them complete, gives at least the smaller population. -/
theorem outside (m p q s D y h : Int) (hm : m = p+q+s) (hs : 0 ≤ s)
    (hd : p*(p-s)+2*s*(q-s)+q*(q-p) ≤ D)
    (hp : p ≤ y)
    (hl : 2*y ≤ m) (ha : 4*D+12*(h*h) < m*m+3*(m-2*y)*(m-2*y)) : h < s := by
  by_cases small : s ≤ h
  · have a := Int.mul_nonneg (show 0 ≤ h-s by omega) (show 0 ≤ h+s by omega)
    have b := Int.mul_nonneg (show 0 ≤ y-p by omega) (show 0 ≤ m-p-y by omega)
    have eq : 4*(p*(p-s)+2*s*(q-s)+q*(q-p)) =
        m*m+3*(m-2*y)*(m-2*y)+12*((y-p)*(m-p-y))-12*(s*s) := by subst m; grind
    have sq : (h-s)*(h+s) = h*h-s*s := by grind
    omega
  omega

/-- The increasing chains with l <= 118 give 95 per path from
    j = 164. Use the rational approximation 26/15 to sqrt 3. -/
theorem two_runs (j l u : Int) (hj : 164 ≤ j) (hl : 0 ≤ l) (hs : l ≤ 118)
    (h : 4*u ≤ 6*(l*l-max 0 (2*l-j)*max 0 (2*l-j)+3)) : u ≤ 95*j := by
  have sq := Int.mul_nonneg (show 0 ≤ 118-l by omega) (show 0 ≤ 118+l by omega)
  have cap : (118-l)*(118+l) = 13924-l*l := by grind
  by_cases low : 2*l ≤ j
  · rw [show max 0 (2*l-j) = 0 by omega,Int.zero_mul] at h
    have ha := Int.mul_nonneg hl (show 0 ≤ j-2*l by omega)
    have hb := Int.mul_nonneg (show 0 ≤ 118-l by omega) (show 0 ≤ j by omega)
    have eq : (118-l)*j+l*(j-2*l) = 118*j-2*(l*l) := by grind
    omega
  rw [show max 0 (2*l-j) = 2*l-j by omega] at h
  have a := Int.mul_nonneg (show 0 ≤ j by omega) (show 0 ≤ 118-l by omega)
  rw [Int.mul_sub,Int.mul_comm j 118] at a
  have b : 0 ≤ (26*l-15*j)*(26*l-15*j) := by
    rcases Int.le_total 0 (26*l-15*j) with t|t
    · exact Int.mul_nonneg t t
    · exact Int.mul_nonneg_of_nonpos_of_nonpos t t
  have eq : 225*(l*l-(2*l-j)*(2*l-j)) =
      120*(j*l)+l*l-(26*l-15*j)*(26*l-15*j) := by grind
  omega

def inner (m : Int) := 3*(m-7)*(m-7)/5+3
def rate (tight : Bool) : Int := if tight then 82 else 92
def B (tight : Bool) (m : Int) :=
  if tight then if m ≤ 176 then 255 else min 278 (274+2*(m-180)) else 258
def gamma (tight : Bool) (m : Int) :=
  if tight then
    if m ≤ 176 then 13400 else 14565+205*max 0 (m-180)-120*max 0 (180-m)
  else max 13403 (14600+150*(m-180))
def limit (tight : Bool) (m j : Int) :=
  let bound := if tight then min (both m) (max (inner m) (95*j)) else both m
  min ((j*j+3)/2) bound

abbrev Window (tight : Bool) (m : Int) := Parts (rate tight)
  (fun j u => u ≤ both m ∧ (tight = true → u ≤ inner m ∨ u ≤ 95*j))

def window (tight : Bool) (m : Int) : Bool :=
  (numbers (2*rate tight) (B tight m)).all (fun j =>
    let z := B tight m-j
    decide (3*limit tight m j-90*j+max 0 (2*z*z-90*z) ≤ 3*gamma tight m))

theorem narrow_checked : (numbers 170 184).all (window true) = true := by decide +kernel
theorem wide_checked : (numbers 170 188).all (window false) = true := by decide +kernel

theorem combine {tight : Bool} {m b M : Int} (h : Window tight m b M)
    (hw : window tight m = true) (hsmall : b ≤ B tight m) :
    M ≤ rate tight*b ∨ M ≤ gamma tight m+30*b := by
  have hr : 3 ≤ rate tight := by cases tight <;> decide
  obtain ⟨_,_,ok|⟨j,u,lo,hj,hs,⟨hc,hh⟩,hv⟩⟩ := isolate hr h
  · exact Or.inl ok
  right
  have he := of_decide_eq_true (List.all_eq_true.mp hw j (belongs lo (by omega)))
  have bound : u ≤ limit tight m j := by
    unfold limit
    cases tight
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have := hh rfl
      simp only [↓reduceIte]; omega
  by_cases low : b-j ≤ 45
  · have := Int.mul_nonneg (show 0 ≤ 2*(b-j) by omega) (show 0 ≤ 45-(b-j) by omega)
    rw [Int.mul_sub, Int.mul_right_comm 2 (b-j) 45] at this
    omega
  have high := Int.mul_nonneg (show 0 ≤ B tight m-b by omega)
    (show 0 ≤ 2*(B tight m-j)+2*(b-j)-90 by omega)
  have eq : (B tight m-b)*(2*(B tight m-j)+2*(b-j)-90) =
      2*(B tight m-j)*(B tight m-j)-90*(B tight m-j)-(2*(b-j)*(b-j)-90*(b-j)) := by grind
  omega

def lower (m k x : Int) :=
  max ((x-2)*(m-x)) (k*(m-k+1)+max 0 ((x-2*k-2)*(m-x)))

def bill (n : Int) : Int :=
  if n ≤ 212 then 164*(n-bonus n)-1202
  else if n ≤ 215 then 165*(n-bonus n)-1206
  else if n ≤ 218 then 168*(n-bonus n)-1242
  else if n ≤ 221 then 170*(n-bonus n)-1250
  else if n ≤ 224 then 173*(n-bonus n)-1262
  else if n ≤ 230 then 175*(n-bonus n)-1282
  else if n ≤ 233 then 177*(n-bonus n)-1296
  else if n ≤ 236 then 179*(n-bonus n)-1304 else 182*(n-bonus n)-1328

def budget (n k x : Int) : Int :=
  let m := n-k
  let t := lower m k x
  let q := n-bonus n
  let c := 4*bill n-8*(m*k)
  let u := k*(m-k+1)
  min (10*(c+q-4)-5*u-85*t) (10*(c-7*t-u-(x-2)*(m-x)))

def tight (n k x : Int) : Bool :=
  let m := n-k
  let y := m-x
  decide (170 ≤ m ∧ m ≤ 184 ∧
    ((n ≤ 233 ∧ m ≤ 182 ∧ 50 ≤ y ∧ y ≤ 74 ∧ 34 ≤ m-2*y ∧
       4*cap n k+1100 < m*m ∧ cap n k < 78*(m-78) ∧ (172 ≤ m ∨ cap n k < 77*(m-77))) ∨
     (234 ≤ n ∧ 176 ≤ m ∧ 53 ≤ y ∧ y ≤ 69 ∧ (n ≤ 236 ∨ 177 ≤ m) ∧
       4*cap n k+768 < m*m ∧ 39 ≤ m-2*y)))

def Account (n k x : Int) : Prop :=
  let m := n-k
  let U := k*(m-k+1)
  ∃ S g z J b v L M : Int, U+g ≤ S ∧ 0 ≤ g ∧ g+2*z ≤ E n ∧
    2*J ≤ bill n ∧
    40*m*k+45*S+360*b+36*v ≤ 40*J+5*(g+z) ∧
    (x-2)*(m-x) ≤ S-z ∧ 0 ≤ z ∧ (x-2*k-2)*(m-x) ≤ g ∧
    0 ≤ v ∧ m*(m-1) ≤ L+S ∧ L ≤ M+8*b+3*v ∧ Window (tight n k x) m b M

def rangeOK (n k x : Int) : Bool :=
  let m := n-k
  let y := m-x
  decide (170 ≤ m ∧ m ≤ 188 ∧ 50 ≤ k ∧ k ≤ 63 ∧ 47 ≤ y ∧ y ≤ 81 ∧
    max (2*y) (m-(y+1)/2) ≤ 164 ∧ 26 ≤ m-2*y ∧ 82 < x ∧
    4*cap n k+600 < m*m ∧ cap n k < 83*(m-83) ∧
    (tight n k x = true → cap n k < 80*(m-80)) ∧ (n ≤ 233 → tight n k x = true))

def costOK (n k x : Int) : Bool :=
  let m := n-k
  let P := budget n k x
  let L := m*(m-1)-lower m k x
  let t := tight n k x
  decide (P < (B t m+1)*720 ∧ (rate t+8)*P < 720*L ∧ 38*P+720*gamma t m < 720*L)

theorem exclude (n k x : Int) (hr : rangeOK n k x = true) (ht : costOK n k x = true) :
    ¬ Account n k x := by
  rintro ⟨S,g,z,J,b,v,L,M,hS,hg,hz,hJ,hpay,hx,hz₀,hx',hv,hL,hM,h⟩
  rw [Int.mul_assoc 40 (n-k)] at hpay
  unfold E at hz
  have low : lower (n-k) k x ≤ S := by unfold lower; omega
  have pay : 720*b+72*v+70*(S-lower (n-k) k x) ≤ budget n k x := by
    unfold budget
    dsimp only
    omega
  obtain ⟨hb,ha,hq⟩ := of_decide_eq_true ht
  have hw : window (tight n k x) (n-k) = true := by
    by_cases e : tight n k x = true
    · rw [e]
      obtain ⟨hl,hu,_⟩ := of_decide_eq_true e
      exact List.all_eq_true.mp narrow_checked _ (belongs hl hu)
    rw [Bool.eq_false_iff.mpr e]
    obtain ⟨hl,hu,_⟩ := of_decide_eq_true hr
    exact List.all_eq_true.mp wide_checked _ (belongs hl hu)
  have h₄ := combine h hw (by omega)
  cases he : tight n k x <;> rw [he] at h₄ ha hq <;> simp only [rate, Bool.false_eq_true, ↓reduceIte] at h₄ ha <;> omega

def M (n k : Int) := min ((if n ≤ 212 then 117 else if n ≤ 215 then 119 else if n ≤ 218 then 121 else if n ≤ 221 then 124 else if n ≤ 224 then 125 else if n ≤ 230 then 128 else if n ≤ 233 then 130 else if n ≤ 236 then 132 else 135)-k) ((n-k-9)/2)
def retained (n k s : Int) := cap n k-2*s*(n-k-2*s)
def rad (n k s : Int) :=
  let u := n-k-s
  (6*retained n k s+4*u*M n k)/(9*(u-M n k))

def endpoints (n k s : Int) : Bool :=
  let u := n-k-s
  let v := rad n k s
  decide (0 < v ∧ 0 < margin u (k+s) 0 ∧ 0 < margin u (k+s) v)

def scan (n k : Int) : Bool :=
  let m := n-k
  let d := cap n k
  let g := omitted n k
  decide (170 ≤ m ∧ 25 ≤ k ∧ k ≤ 63 ∧ d < (m-6)*(m-12) ∧
      0 ≤ g ∧ g < 7*(m-8-d/m-k-1) ∧ 0 < M n k ∧ 2*M n k < m-8) &&
    (numbers 0 6).all (endpoints n k) &&
    (numbers (M n k+1) (m-9)).all (fun x =>
      decide (d < x*(m-x) ∨ g < (x-2*k-2)*(m-x)) ||
        (rangeOK n k x && costOK n k x))

def test (n k : Int) : Bool :=
  let m := n-k
  decide (204 ≤ m ∧ 1 ≤ k ∧ 64*(k+4) ≤ 15*(m-4)) ||
    decide (bound n k < minimum n k) || scan n k

theorem checked : (numbers 228 239).all (fun n =>
    (numbers 4 (n-161)).all (test n)) = true := by decide +kernel

theorem classify (n k d g : Int) (hl : 228 ≤ n) (hu : n ≤ 239)
    (hk : 1 ≤ k) (hm : 161 ≤ n-k) (h : 4 ≤ k → Cover n k d g) :
    Small (n-k) k ∨ (scan n k = true ∧ d ≤ cap n k ∧ g ≤ omitted n k) := by
  by_cases small : k ≤ 3
  · exact Or.inl (covers_small n k (Or.inl ⟨by omega,small⟩) hk)
  obtain ⟨S,b,v,L,hlo,hg,he,hhi,hv,hJ,hL,hM,hD⟩ := (h (by omega)).count
  have hw : 450 ≤ W n (n-k) := by
    unfold W
    repeat' first | omega | split
  have hb : S ≤ bound n k := eliminate _ _ _ _ _ _ hw hv hJ hL hM
  have ht := List.all_eq_true.mp (List.all_eq_true.mp checked n (belongs hl hu))
    k (belongs (by omega) (by omega))
  unfold test at ht
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
  rcases ht with (yes|no)|good
  · exact Or.inl (by unfold Small; omega)
  · omega
  · unfold cap omitted
    exact Or.inr ⟨good,by omega,by omega⟩

theorem gap (n k x : Int) (ht : scan n k = true)
    (hd : x*(n-k-x) ≤ cap n k)
    (he : (x-2*k-2)*(n-k-x) ≤ omitted n k)
    (hs : rangeOK n k x = true → Account n k x) :
    x ≤ M n k ∨ n-k-8 ≤ x := by
  apply Classical.byContradiction
  intro hh
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).2 x
    (belongs (by omega) (by omega))
  rcases Bool.or_eq_true_iff.mp h with g|g
  · have := of_decide_eq_true g
    omega
  obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp g
  exact exclude n k x hr hc (hs hr)

theorem endpoint_proof (n k s r : Int) (hm : 157 ≤ n-k)
    (h₀ : 0 < M n k) (hm' : 2*M n k < n-k-8) (ht : (numbers 0 6).all (endpoints n k) = true)
    (hs : 0 ≤ s) (hs' : s ≤ 6) (hr : 0 ≤ r)
    (h : Energy (n-k-s) r (M n k) (retained n k s)) :
    0 < margin (n-k-s) (k+s) r := by
  obtain ⟨_,hlo,hhi⟩ := of_decide_eq_true (List.all_eq_true.mp ht s (belongs hs hs'))
  have hv : r ≤ rad n k s := by
    apply (Int.le_ediv_iff_mul_le (show 0 < 9*(n-k-s-M n k) by omega)).2
    have he := energy _ _ _ _ (by omega) hr h₀ h
    rw [Int.mul_comm r,Int.mul_right_comm 9]
    exact he
  let u := n-k-s
  let v := rad n k s
  by_cases good : 0 ≤ 2*u-2*r-3*(k+s)-3
  · have ha := Int.mul_nonneg hr good
    have eq : margin u (k+s) r = margin u (k+s) 0+r*(2*u-2*r-3*(k+s)-3) := by
      unfold margin; grind
    unfold u at *
    omega
  have ha := Int.mul_nonneg (show 0 ≤ v-r from Int.sub_nonneg.mpr hv)
    (show 0 ≤ 2*(v+r)-2*u+3*(k+s)+3 by unfold v; omega)
  have eq : margin u (k+s) r = margin u (k+s) v+(v-r)*(2*(v+r)-2*u+3*(k+s)+3) := by
    unfold margin; grind
  unfold v u at *
  omega

theorem reinsertion (n k s r : Int) (ht : scan n k = true)
    (hs : 0 ≤ s) (hs' : s ≤ 6) (hr : 0 ≤ r)
    (h : Energy (n-k-s) r (M n k) (retained n k s)) :
    0 < margin (n-k-s) (k+s) r := by
  have hd := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1
  obtain ⟨hm,_,_,_,_,_,h₀,hm'⟩ := of_decide_eq_true hd.1
  exact endpoint_proof _ _ _ _ (by omega) h₀ hm' hd.2 hs hs' hr h

/-- In the nonuniform large-cubic case geometry supplies either an
    intermediate overlap or a closed retained coset. In the latter
    case the outlier charge and the augmented inequality are needed
    before knowing the numerical bounds on outliers or holes. -/
def Large (n : Int) : Prop :=
  ∃ k d g : Int, 1 ≤ k ∧ 161 ≤ n-k ∧ ¬ Small (n-k) k ∧
    (4 ≤ k → Cover n k d g) ∧
    ((∃ x : Int, M n k < x ∧ x < n-k-8 ∧ x*(n-k-x) ≤ d ∧
      (x-2*k-2)*(n-k-x) ≤ g ∧ (rangeOK n k x = true → Account n k x)) ∨
     (∃ s r : Int, 0 ≤ s ∧ 0 ≤ r ∧ s*(n-k-8-d/(n-k)-k-1) ≤ g ∧
      Energy (n-k-s) r (M n k) (d-2*s*(n-k-2*s)) ∧ margin (n-k-s) (k+s) r ≤ 0))

theorem exclude_large (n : Int) (lo : 228 ≤ n) (hi : n ≤ 239) : ¬ Large n := by
  rintro ⟨k,d,g,hk,hm,hn,hc,alt⟩
  rcases classify n k d g lo hi hk hm hc with short|⟨ht,hd,hg⟩
  · exact hn short
  rcases alt with ⟨x,hx,hx',h₁,h₂,h₃⟩|⟨s,r,hs,hr,hout,hE,hmargin⟩
  · have := gap n k x ht (Int.le_trans h₁ hd) (Int.le_trans h₂ hg) h₃
    omega
  obtain ⟨_,_,_,_,_,h₇,_⟩ := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).1
  have hdiv := Int.ediv_le_ediv (show 0 < n-k by omega) hd
  have hsmall : s ≤ 6 := by
    by_cases high : 7 ≤ s
    · have hprod := Int.mul_nonneg (show 0 ≤ s-7 by omega)
        (show 0 ≤ n-k-8-d/(n-k)-k-1 by omega)
      rw [Int.sub_mul] at hprod
      omega
    omega
  have hE' : Energy (n-k-s) r (M n k) (retained n k s) := by
    obtain ⟨b,e,hb,hD,ha,hl,hu⟩ := hE.counts
    exact ⟨b,e,hb,by unfold retained; omega,ha,hl,hu⟩
  have := reinsertion n k s r ht hs hsmall hr hE'
  omega

end OrchardDiagonal
#print axioms OrchardDiagonal.off_diagonal
#print axioms OrchardDiagonal.pairs_checked
#print axioms OrchardDiagonal.pair_rate
#print axioms OrchardDiagonal.outside
#print axioms OrchardDiagonal.two_runs
#print axioms OrchardDiagonal.narrow_checked
#print axioms OrchardDiagonal.wide_checked
#print axioms OrchardDiagonal.combine
#print axioms OrchardDiagonal.exclude
#print axioms OrchardDiagonal.checked
#print axioms OrchardDiagonal.classify
#print axioms OrchardDiagonal.gap
#print axioms OrchardDiagonal.reinsertion
#print axioms OrchardDiagonal.exclude_large
