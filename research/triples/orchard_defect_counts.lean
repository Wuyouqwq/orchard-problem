import triples.orchard_defect_cross

/- Count potential contributions for all multiplicities, not just 2 and 3. -/
namespace OrchardDefect

variable {V : List Nat} {E : List Edge} {H : Side} {L : List Strand}

def size (l : Strand) : Int := l.pts.length

def phi (r : Int) : Int :=
  let u := (r+1)/2
  u*(u-1)/2

def extra (r : Int) : Int := phi r - (if r = 3 then 1 else 0)

def potential (L : List Strand) := tot L (fun l => phi (size l))
def triples (L : List Strand) := tot L (fun l => if size l = 3 then 1 else 0)
def rich (L : List Strand) := tot L (fun l => extra (size l))
def net8 (V : List Nat) (E : List Edge) (H : Side) :=
  4 * orderedScore E H - (qSum V E - V.length)

theorem split_potential (L : List Strand) :
    potential L = triples L + rich L := by
  unfold rich extra
  rw [tot_minus]
  unfold potential triples
  omega

theorem extra_nn (r : Int) : 0 ≤ extra r := by
  unfold extra phi
  by_cases h : r = 3
  · subst r
    decide
  rw [ite_eq_right h]
  dsimp only
  generalize (r+1)/2 = u
  have h' : 0 ≤ u*(u-1) := by
    by_cases hu : u ≤ 0
    · exact Int.mul_nonneg_of_nonpos_of_nonpos hu (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  omega

theorem rich_nn (L : List Strand) : 0 ≤ rich L :=
  tot_nonneg (fun l _ => extra_nn (size l))

theorem twice_choose (u : Int) : 2 * (u*(u-1)/2) = u*(u-1) := by
  obtain ⟨q, hq⟩ : ∃ q, u = 2*q ∨ u = 2*q+1 := ⟨u/2, by omega⟩
  have ha : ∃ z, u*(u-1) = 2*z := by
    rcases hq with h|h
    · exact ⟨q*(u-1), by grind⟩
    · exact ⟨u*q, by grind⟩
  obtain ⟨z, hz⟩ := ha
  omega

theorem phi_line (r : Int) :
    8*phi r = r*(r-1) + (if r%2 = 1 then r-1 else 0) -
      (if r%2 = 1 then 0 else r) := by
  unfold phi
  dsimp only
  generalize hu : (r+1)/2 = u
  have h := twice_choose u
  by_cases hr : r%2 = 1
  · rw [ite_eq_left hr, ite_eq_left hr]
    have hx : r = 2*u-1 := by omega
    rw [show r*(r-1)+(r-1)-0 = 4*(u*(u-1)) by grind]
    omega
  · rw [ite_eq_right hr, ite_eq_right hr]
    have hx : r = 2*u := by omega
    rw [show r*(r-1)+0-r = 4*(u*(u-1)) by grind]
    omega

theorem countPairs {W : List Nat} (hn : W.Nodup) :
    paired W (fun i j => 1 - pin i j) = (W.length : Int)*(W.length-1 : Int) := by
  have hr (i : Nat) (hi : i ∈ W) : tot W (fun j => pin i j) = 1 := by
    simpa using sum_pin hn hi (fun _ => 1)
  unfold paired
  calc
    _ = tot W (fun _ => 1 * ((W.length:Int)-1)) := by
      apply tot_congr
      intro i hi
      rw [tot_minus, tot_one, hr i hi, Int.one_mul]
    _ = _ := by rw [tot_right, tot_one]

theorem linePairs (G : Layout V E H L) :
    tot L (fun l => size l*(size l-1)) = (V.length:Int)*(V.length-1 : Int) := by
  rw [← countPairs G.simple, G.cover _ (by intro i; simp [pin])]
  exact tot_congr (fun l hl => (countPairs (G.lines l hl)).symm)

/-- The chosen matching on each even line has half as many edges as points. -/
structure Sizes (E : List Edge) (L : List Strand) : Prop where
  parity : ∀ l ∈ L, l.live = true ↔ size l % 2 = 1
  counted : tot L (fun l => if l.live then 0 else size l) = 2 * E.length

theorem all_sizes (G : Layout V E H L) (M : Sizes E L) :
    8 * potential L = (V.length : Int)*(V.length-1 : Int) + oddTotal L - 2 * E.length := by
  unfold potential oddTotal
  rw [← tot_left, ← linePairs G, ← M.counted, ← tot_plus, ← tot_minus]
  apply tot_congr
  intro l hl
  simp only [M.parity l hl, phi_line, size]

/-- The exact edge expression for the potential of an even set. -/
theorem even_count (G : Layout V E H L) (S : Straight V E H) (M : Sizes E L) :
    8 * (triples L + rich L) = (V.length:Int)*(V.length-2 : Int) + net8 V E H := by
  rw [← split_potential, all_sizes G M]
  unfold net8
  rw [crossing G S]
  grind

theorem integer_bound (G : Layout V E H L) (S : Straight V E H) (M : Sizes E L) :
    8 * (triples L + rich L) - (V.length:Int)*(V.length-2 : Int) ≤
      4 * orderedScore E H := by
  rw [even_count G S M]
  have := q_min S
  unfold net8
  omega

theorem twenty (G : Layout V E H L) (S : Straight V E H) (M : Sizes E L)
    (hn : V.length = 20) (ht : 58 ≤ triples L)
    {d : Int} (hd : orderedScore E H = 2*d) : 13 + rich L ≤ d := by
  have h := integer_bound G S M
  rw [hn] at h
  omega

theorem twentyTwo (G : Layout V E H L) (S : Straight V E H) (M : Sizes E L)
    (hn : V.length = 22) (ht : 71 ≤ triples L)
    {d : Int} (hd : orderedScore E H = 2*d) : 16 + rich L ≤ d := by
  have h := integer_bound G S M
  rw [hn] at h
  omega

#print axioms even_count
#print axioms twenty
#print axioms twentyTwo
theorem phi_step (r : Int) :
    2 * phi (r-1) = 2 * phi r - (r-1) + (if r%2 = 1 then 0 else r-1) := by
  have h₁ := phi_line r
  have h₂ := phi_line (r-1)
  rw [show (r-1)*(r-1-1) = r*(r-1)-2*(r-1) by grind] at h₂
  split <;> split at h₁ <;> split at h₂ <;> omega

def old (p : Nat) (l : Strand) : Int := if p ∈ l.pts then size l - 1 else 0

def removed (p : Nat) (l : Strand) : Int :=
  phi (if p ∈ l.pts then size l - 1 else size l)

def evenDegree (L : List Strand) (p : Nat) : Int :=
  tot L (fun l => if size l % 2 = 1 then 0 else old p l)

theorem removal (K : List Strand) (p : Nat) :
    2 * tot K (removed p) = 2 * potential K - tot K (old p) + evenDegree K p := by
  unfold potential evenDegree
  rw [← tot_left, ← tot_left, ← tot_minus, ← tot_plus]
  apply tot_congr
  intro l _
  by_cases h : p ∈ l.pts
  · simp only [removed, old, h, ite_true, phi_step]
  · simp [removed, old, h]

/-- V,E,H,L are the diagram after deleting p. The old lines with a
    single point left have zero potential. -/
theorem odd_count (G : Layout V E H L) (S : Straight V E H) (M : Sizes E L)
    {n : Int} (hn : (V.length:Int) = n - 1)
    (K : List Strand) (p : Nat) (hp : tot K (old p) = n - 1)
    (hd : potential L = tot K (removed p)) :
    net8 V E H = 8 * (triples K + rich K) - (n*n - 1) + 4 * evenDegree K p := by
  have h₁ := even_count G S M
  have h₂ := removal K p
  rw [← split_potential, hd, hn, show (n-1)*(n-1-2) = n*n-4*n+3 by grind] at h₁
  rw [hp] at h₂
  rw [← split_potential]
  omega

theorem twentyOne (G : Layout V E H L) (S : Straight V E H) (M : Sizes E L)
    (hn : V.length = 20) (K : List Strand) (p : Nat)
    (hp : tot K (old p) = 20) (hd : potential L = tot K (removed p))
    (ht : triples K = 65) (hr : rich K = 0) (he : evenDegree K p = 0) :
    net8 V E H = 80 := by
  rw [odd_count G S M (n := 21) (by omega) K p hp hd, ht, hr, he]
  decide

/-- An isolated vertex sees the same alternating product throughout a
    line except for the other ranks' signs. A path from infinity changes
    the total by -4 per positive crossing. -/
theorem winding_value {m w s : Int} (hs : s = 1 ∨ s = -1)
    (hi : s * (1 - 2*m) = 1 - 4*w) :
    w = (if m%2 = 0 then m/2 else -(m/2)) ∧
    (2 ≤ m → w ≠ 0) ∧ (0 ≤ m → m/2 = w.natAbs) := by
  rcases hs with h|h <;> rw [h] at hi <;> split <;> omega

#print axioms odd_count
#print axioms twentyOne
#print axioms winding_value

end OrchardDefect
