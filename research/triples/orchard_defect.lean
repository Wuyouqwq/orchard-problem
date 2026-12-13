import Std

/-!
Signed defect graphs. Arbitrary finite vertex lists, with no numerical
profile or bound on their size. The input to the incidence theorem consists
of local data on single lines and endpoint incidence. See defect.md for
the real-plane interpretation and the boundary of this formalization.
-/

namespace OrchardDefect

variable {α β : Type}

def tot (xs : List α) (f : α → Int) : Int := (xs.map f).sum

@[simp] theorem tot_nil (f : α → Int) : tot [] f = 0 := rfl

@[simp] theorem tot_cons (a : α) (xs : List α) (f : α → Int) :
    tot (a :: xs) f = f a + tot xs f := by simp [tot]

theorem tot_congr {xs : List α} {f g : α → Int}
    (h : ∀ i ∈ xs, f i = g i) : tot xs f = tot xs g :=
  congrArg List.sum (List.map_congr_left h)

theorem tot_mono {xs : List α} {f g : α → Int}
    (h : ∀ i ∈ xs, f i ≤ g i) : tot xs f ≤ tot xs g := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h₀ := h a (by simp)
    have h₁ := ih (fun i hi => h i (by simp [hi]))
    simp only [tot_cons]
    omega

theorem tot_zero (xs : List α) : tot xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all

theorem tot_one (xs : List α) : tot xs (fun _ => 1) = (xs.length : Int) := by
  induction xs <;> simp_all <;> omega

theorem tot_plus (xs : List α) (f g : α → Int) :
    tot xs (fun i => f i + g i) = tot xs f + tot xs g := by
  induction xs <;> simp_all <;> omega

theorem tot_minus (xs : List α) (f g : α → Int) :
    tot xs (fun i => f i - g i) = tot xs f - tot xs g := by
  induction xs <;> simp_all <;> omega

theorem tot_left (xs : List α) (m : Int) (f : α → Int) :
    tot xs (fun i => m * f i) = m * tot xs f := by
  induction xs <;> simp_all [Int.mul_add]

theorem tot_right (xs : List α) (m : Int) (f : α → Int) :
    tot xs (fun i => f i * m) = tot xs f * m := by
  induction xs <;> simp_all [Int.add_mul]

theorem tot_swap (xs : List α) (ys : List β) (f : α → β → Int) :
    tot xs (fun x => tot ys (f x)) =
    tot ys (fun y => tot xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [tot_zero]
  | cons x xs ih => simp only [tot_cons, ih, tot_plus]

theorem tot_nonneg {xs : List α} {f : α → Int}
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ tot xs f := by
  rw [← tot_zero xs]
  exact tot_mono h

def pin [DecidableEq α] (i j : α) : Int := if i = j then 1 else 0

theorem tot_pin [DecidableEq α] {xs : List α} {i : α} (hn : xs.Nodup)
    (f : α → Int) :
    tot xs (fun j => pin i j * f j) = if i ∈ xs then f i else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    by_cases h : i = a
    · subst a
      simp only [tot_cons, ih ht]
      simp [pin, ha]
    · simp only [tot_cons, ih ht]
      simp [pin, h]

theorem sum_pin [DecidableEq α] {xs : List α} {i : α}
    (hn : xs.Nodup) (hi : i ∈ xs) (f : α → Int) :
    tot xs (fun j => pin i j * f j) = f i := by simp [tot_pin hn, hi]

/-- A direction assigned to each segment, not an orientation of the graph.
  The sign is unchanged when its two endpoints are interchanged. -/
structure Edge where
  a : Nat
  b : Nat
  sign : Int
deriving DecidableEq

abbrev Mask := Nat → Int
abbrev Side := Edge → Mask

def ends (V : List Nat) (e : Edge) : Prop := e.a ∈ V ∧ e.b ∈ V

def flow (e : Edge) (i : Nat) : Int :=
  e.sign * (pin e.a i - pin e.b i)

def row (E : List Edge) (H : Side) (i j : Nat) : Int :=
  tot E (fun e => flow e i * H e j)

def jump (H : Side) (x : Mask) (e f : Edge) : Int :=
  x f.a * H e f.a - x f.b * H e f.b

def atom (H : Side) (x y : Mask) (e f : Edge) : Int :=
  (e.sign * jump H x f e) * (f.sign * jump H y e f)

def traceForm (V : List Nat) (E : List Edge) (H : Side) (x y : Mask) : Int :=
  tot V (fun i => tot V (fun j => x i * y j * row E H i j * row E H j i))

def edgeForm (E : List Edge) (H : Side) (x y : Mask) : Int :=
  tot E (fun e => tot E (fun f => atom H x y e f))

theorem contract {V : List Nat} {e : Edge} (hn : V.Nodup) (he : ends V e)
    (g : Mask) :
    tot V (fun i => flow e i * g i) = e.sign * (g e.a - g e.b) := by
  simp only [flow, Int.mul_assoc, Int.sub_mul, tot_left, tot_minus,
    sum_pin hn he.1, sum_pin hn he.2]

theorem expandPair (E : List Edge) (H : Side) (x y : Mask) (i j : Nat) :
    x i * y j * row E H i j * row E H j i =
      tot E (fun e => tot E (fun f =>
        (flow e i * (x i * H f i)) * (flow f j * (y j * H e j)))) := by
  unfold row
  rw [← tot_left E (x i * y j), ← tot_right]
  apply tot_congr
  intro e _
  rw [← tot_left]
  apply tot_congr
  intro f _
  grind

theorem expandVertex (V : List Nat) (E : List Edge) (H : Side) (x y : Mask)
    (i : Nat) (hn : V.Nodup) (he : ∀ e ∈ E, ends V e) :
    tot V (fun j => x i * y j * row E H i j * row E H j i) =
      tot E (fun e => tot E (fun f =>
        (flow e i * (x i * H f i)) * (f.sign * jump H y e f))) := by
  simp only [expandPair]
  rw [tot_swap V E]
  apply tot_congr
  intro e _
  rw [tot_swap V E]
  apply tot_congr
  intro f hf
  rw [tot_left, contract hn (he f hf)]
  rfl

/-- Change from a sum over ordered vertex pairs to one over ordered
    edge pairs, including the two diagonals on the respective sides. -/
theorem expand (V : List Nat) (E : List Edge) (H : Side) (x y : Mask)
    (hn : V.Nodup) (he : ∀ e ∈ E, ends V e) :
    traceForm V E H x y = edgeForm E H x y := by
  unfold traceForm edgeForm
  simp only [fun i => expandVertex V E H x y i hn he]
  rw [tot_swap V E]
  apply tot_congr
  intro e he'
  rw [tot_swap V E]
  apply tot_congr
  intro f _
  rw [tot_right, contract hn (he e he')]
  rfl

/-- marks on points of an odd line are 1,-1,1,...,1 in affine order.
    An even line is muted. -/
structure Strand where
  pts : List Nat
  mark : Mask
  live : Bool

def onLine (l : Strand) (x y : Mask) : Int :=
  if l.live then
    tot l.pts (fun i => x i * y i) -
    tot l.pts (fun i => x i * l.mark i) * tot l.pts (fun j => y j * l.mark j)
  else 0

def paired (V : List Nat) (k : Nat → Nat → Int) : Int :=
  tot V (fun i => tot V (fun j => k i j))

/-- Pair coverage is needed only for off-diagonal entries.
    The hypotheses on a row are pointwise, not trace identities. -/
structure Layout (V : List Nat) (E : List Edge) (H : Side)
    (L : List Strand) : Prop where
  simple : V.Nodup
  endsIn : ∀ e ∈ E, ends V e
  cover : ∀ k : Nat → Nat → Int, (∀ i, k i i = 0) →
    paired V k = tot L (fun l => paired l.pts k)
  diag : ∀ i, row E H i i = 0
  lines : ∀ l ∈ L, l.pts.Nodup
  sign : ∀ l ∈ L, l.live = true →
    ∀ i ∈ l.pts, l.mark i * l.mark i = 1
  balanced : ∀ l ∈ L, l.live = true → tot l.pts l.mark = 1
  localPair : ∀ l ∈ L, ∀ i ∈ l.pts, ∀ j ∈ l.pts, i ≠ j →
    row E H i j * row E H j i = if l.live then -(l.mark i * l.mark j) else 0

variable {V : List Nat} {E : List Edge} {H : Side} {L : List Strand}

theorem oneLine (G : Layout V E H L) {l : Strand} (hl : l ∈ L)
    (x y : Mask) : traceForm l.pts E H x y = onLine l x y := by
  unfold traceForm onLine
  split
  next h =>
    have eq : ∀ i ∈ l.pts, ∀ j ∈ l.pts,
        x i * y j * row E H i j * row E H j i =
        pin i j * (x j * y j) - (x i * l.mark i) * (y j * l.mark j) := by
      intro i hi j hj
      by_cases hij : i = j
      · subst j
        have hm := G.sign l hl h i hi
        simp only [G.diag, pin, ite_true]
        grind
      · have hrow := G.localPair l hl i hi j hj hij
        simp only [h, ite_true] at hrow
        simp only [pin, ite_eq_right hij]
        rw [Int.mul_assoc (x i * y j), hrow]
        grind
    calc
      _ = tot l.pts (fun i => x i * y i -
          x i * l.mark i * tot l.pts (fun j => y j * l.mark j)) := by
        apply tot_congr
        intro i hi
        rw [tot_congr (eq i hi), tot_minus, sum_pin (G.lines l hl) hi, tot_left]
      _ = _ := by rw [tot_minus, tot_right]
  next h =>
    have eq : ∀ i ∈ l.pts, ∀ j ∈ l.pts,
        x i * y j * row E H i j * row E H j i = 0 := by
      intro i hi j hj
      by_cases hij : i = j
      · subst j
        simp [G.diag]
      · rw [Int.mul_assoc (x i * y j), G.localPair l hl i hi j hj hij, ite_eq_right h]
        simp
    apply Eq.trans _ (tot_zero l.pts)
    apply tot_congr
    intro i hi
    exact (tot_congr (eq i hi)).trans (tot_zero _)

/-- The bilinear identity holds for arbitrary integer masks. -/
theorem weighted (G : Layout V E H L) (x y : Mask) :
    edgeForm E H x y = tot L (fun l => onLine l x y) := by
  rw [← expand V E H x y G.simple G.endsIn]
  let k := fun i j => x i * y j * row E H i j * row E H j i
  have h : ∀ i, k i i = 0 := by intro i; simp [k, G.diag]
  change paired V k = _
  rw [G.cover k h]
  exact tot_congr (fun l hl => oneLine G hl x y)

/-- Penalty for a union of components on a single line. -/
def lineCut (l : Strand) (x : Mask) : Int :=
  let d := tot l.pts (fun i => x i * l.mark i)
  if l.live then d * (d-1) else 0

def comp (x : Mask) : Mask := fun i => 1 - x i

theorem cut_eq (G : Layout V E H L) {x : Mask} (hx : ∀ i, x i = 0 ∨ x i = 1) :
    edgeForm E H x (comp x) = tot L (fun l => lineCut l x) := by
  rw [weighted G]
  apply tot_congr
  intro l hl
  unfold onLine lineCut
  by_cases h : l.live = true
  · have hz : tot l.pts (fun i => x i * comp x i) = 0 := by
      apply Eq.trans _ (tot_zero l.pts)
      apply tot_congr
      intro i _
      rcases hx i with h₁ | h₁ <;> simp [comp, h₁]
    rw [ite_eq_left h, hz]
    simp only [comp, Int.sub_mul, Int.one_mul, tot_minus, G.balanced l hl h,
      h, ite_true]
    grind
  · simp [h]

theorem lineCut_nonneg (l : Strand) (x : Mask) : 0 ≤ lineCut l x := by
  unfold lineCut
  dsimp only
  split
  · generalize tot _ _ = d
    by_cases h : d ≤ 0
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  · omega

theorem cut_nonneg (G : Layout V E H L) {x : Mask} (hx : ∀ i, x i = 0 ∨ x i = 1) :
    0 ≤ edgeForm E H x (comp x) := by
  rw [cut_eq G hx]
  exact tot_nonneg (fun l _ => lineCut_nonneg l x)

def ones : Mask := fun _ => 1
def oddTotal (L : List Strand) : Int :=
  tot L (fun l => if l.live then (l.pts.length : Int) - 1 else 0)

theorem trace (G : Layout V E H L) : edgeForm E H ones ones = oddTotal L := by
  rw [weighted G]
  apply tot_congr
  intro l hl
  by_cases h : l.live = true
  · simp [onLine, ones, h, tot_one, G.balanced l hl h]
  · simp [onLine, h]

#print axioms weighted
#print axioms cut_eq
#print axioms trace

end OrchardDefect
