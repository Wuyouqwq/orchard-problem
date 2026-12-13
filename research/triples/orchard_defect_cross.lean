import triples.orchard_defect

/- Segment corrections and consequences of the bilinear identity. -/
namespace OrchardDefect
variable {V : List Nat} {E : List Edge} {H : Side} {L : List Strand}

def atEnd (e : Edge) (i : Nat) : Int := pin e.a i + pin e.b i

def incident (e : Edge) (i : Nat) : Int := e.sign * atEnd e i

def balance (E : List Edge) (i : Nat) : Int := tot E (fun e => incident e i)
def qSum (V : List Nat) (E : List Edge) : Int :=
  tot V (fun i => balance E i * balance E i)

def shared (V : List Nat) (e f : Edge) : Int :=
  tot V (fun i => atEnd e i * atEnd f i)

def step (H : Side) (e f : Edge) : Int := H e f.a - H e f.b

def oppositeSteps (a b k : Int) : Prop :=
  (a = k ∧ b = -k) ∨ (a = -k ∧ b = k)

instance (a b k : Int) : Decidable (oppositeSteps a b k) := by
  unfold oppositeSteps
  infer_instance

/-- On a pair of distinct segments we record the position test at
    their four endpoints. Collinear segments can be disjoint. -/
def position (V : List Nat) (H : Side) (e f : Edge) : Prop :=
  let a := step H e f
  let b := step H f e
  (e = f ∧ shared V e f = 2 ∧ a = 0) ∨
  (e ≠ f ∧ shared V e f = 1 ∧ oppositeSteps a b 1) ∨
  (e ≠ f ∧ shared V e f = 0 ∧ (a = 0 ∨ b = 0 ∨ oppositeSteps a b 2))

structure Straight (V : List Nat) (E : List Edge) (H : Side) : Prop where
  simple : E.Nodup
  signs : ∀ e ∈ E, e.sign * e.sign = 1
  test : ∀ e ∈ E, ∀ f ∈ E, position V H e f
  odd : ∀ i ∈ V, balance E i % 2 = 1

/-- +1 for a transverse pair of opposite signs, -1 for equal signs. -/
def score (H : Side) (e f : Edge) : Int :=
  if oppositeSteps (step H e f) (step H f e) 2 then -(e.sign*f.sign) else 0

def orderedScore (E : List Edge) (H : Side) : Int :=
  tot E (fun e => tot E (score H e))

def touch (V : List Nat) (e f : Edge) : Int :=
  tot V (fun i => incident e i * incident f i)

theorem touch_shared (V : List Nat) (e f : Edge) :
    touch V e f = e.sign * f.sign * shared V e f := by
  unfold touch shared
  rw [← tot_left]
  apply tot_congr
  intro i _
  unfold incident
  grind

theorem single (S : Straight V E H) {e f : Edge} (he : e ∈ E) (hf : f ∈ E) :
    atom H ones ones e f =
    2 * pin e f - touch V e f + 4 * score H e f := by
  have hp := S.test e he f hf
  have hs := S.signs e he
  have hu : ∀ a b, jump H ones a b = step H a b :=
    fun a b => by simp [jump, ones, step]
  rw [touch_shared]
  unfold atom score pin
  rw [hu, hu]
  dsimp only [position, oppositeSteps] at hp
  unfold oppositeSteps
  rcases hp with ⟨rfl, h, hh⟩ | ⟨h,h₀,h₁ | h₁⟩ | ⟨h,h₀,h₁ | h₁ | h₁ | h₁⟩
  · simp [h, hh, hs]
  · simp [h, h₀, h₁.1, h₁.2] <;> grind
  · simp [h, h₀, h₁.1, h₁.2] <;> grind
  · simp [h, h₀, h₁]
  · simp [h, h₀, h₁]
  · simp [h, h₀, h₁.1, h₁.2] <;> grind
  · simp [h, h₀, h₁.1, h₁.2] <;> grind

theorem touchSum (V : List Nat) (E : List Edge) :
    tot E (fun e => tot E (fun f => touch V e f)) = qSum V E := by
  unfold touch qSum balance
  have eq (e : Edge) : tot E (fun f => tot V (fun i => incident e i * incident f i)) =
      tot V (fun i => incident e i * tot E (fun f => incident f i)) := by
    rw [tot_swap E V]
    simp only [tot_left]
  simp only [eq]
  rw [tot_swap E V]
  simp only [tot_right]

theorem pinSum (h : E.Nodup) :
    tot E (fun e => tot E (fun f => pin e f)) = (E.length : Int) := by
  rw [← tot_one E]
  apply tot_congr
  intro e he
  simpa using sum_pin h he (fun _ => 1)

/-- Both sums over edges are ordered. In particular the ordinary geometric
    crossing difference is one half of orderedScore. -/
theorem crossing (G : Layout V E H L) (S : Straight V E H) :
    4 * orderedScore E H = oddTotal L - 2 * E.length + qSum V E := by
  have eq : edgeForm E H ones ones =
      tot E (fun e => tot E (fun f =>
        2 * pin e f - touch V e f + 4 * score H e f)) :=
    tot_congr (fun _ he => tot_congr (fun _ hf => single S he hf))
  simp only [trace G, tot_plus, tot_minus, tot_left, touchSum, pinSum S.simple] at eq
  unfold orderedScore
  omega

theorem q_min (S : Straight V E H) : (V.length : Int) ≤ qSum V E := by
  rw [← tot_one V]
  apply tot_mono
  intro i hi
  have h := S.odd i hi
  by_cases hc : balance E i ≤ 0
  · have hh : 1 ≤ -balance E i := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hh (show 0 ≤ -balance E i by omega)
    rw [Int.neg_mul_neg, Int.mul_one] at hmul
    omega
  · have hh : 1 ≤ balance E i := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hh (show 0 ≤ balance E i by omega)
    rw [Int.mul_one] at hmul
    omega

theorem crossing_min (G : Layout V E H L) (S : Straight V E H) :
    oddTotal L - 2 * E.length + V.length ≤ 4 * orderedScore E H := by
  rw [crossing G S]
  have := q_min S
  omega

/-- Constant on each reduced edge. This is exactly what is needed for
    the indicator of a union of components. -/
def isUnion (E : List Edge) (x : Mask) : Prop :=
  (∀ i, x i = 0 ∨ x i = 1) ∧ ∀ e ∈ E, x e.a = x e.b

def cutScore (E : List Edge) (H : Side) (x : Mask) : Int :=
  tot E (fun e => tot E (fun f => x e.a * (1 - x f.a) * score H e f))

theorem contact_zero {x : Mask} (hx : isUnion E x)
    {e f : Edge} (he : e ∈ E) (hf : f ∈ E) (hne : x e.a ≠ x f.a) :
    touch V e f = 0 := by
  have he' := hx.2 e he
  have hf' := hx.2 f hf
  apply Eq.trans _ (tot_zero V)
  apply tot_congr
  intro i _
  by_cases h : e.a = i ∨ e.b = i
  · have h₁ : f.a ≠ i := by grind
    have h₂ : f.b ≠ i := by grind
    simp [incident, atEnd, pin, h₁, h₂]
  · have h₁ : e.a ≠ i := by grind
    have h₂ : e.b ≠ i := by grind
    simp [incident, atEnd, pin, h₁, h₂]

theorem atom_cut (S : Straight V E H) {x : Mask} (hx : isUnion E x)
    {e f : Edge} (he : e ∈ E) (hf : f ∈ E) :
    atom H x (comp x) e f = 4 * (x e.a * (1 - x f.a) * score H e f) := by
  have he' := hx.2 e he
  have hf' := hx.2 f hf
  have lin : atom H x (comp x) e f =
      x e.a * (1 - x f.a) * atom H ones ones e f := by
    simp only [atom, comp, jump, ones, ← he', ← hf']
    grind
  rw [lin]
  by_cases h : x e.a = x f.a
  · rcases hx.1 f.a with h₁ | h₁ <;> simp [h, h₁]
  · have hne : e ≠ f := by grind
    rw [single S he hf, contact_zero hx he hf h]
    simp [pin, hne]
    grind

/-- Each pair across this component cut is counted only once.
    The sum of d*(d-1) is always divisible by four. -/
theorem local_crossing (G : Layout V E H L) (S : Straight V E H)
    {x : Mask} (hx : isUnion E x) :
    4 * cutScore E H x = tot L (fun l => lineCut l x) := by
  rw [← cut_eq G hx.1]
  unfold edgeForm cutScore
  rw [← tot_left]
  apply tot_congr
  intro e he
  rw [← tot_left]
  exact tot_congr (fun _ hf => (atom_cut S hx he hf).symm)

theorem local_min (G : Layout V E H L) (S : Straight V E H)
    {x : Mask} (hx : isUnion E x) : 0 ≤ cutScore E H x := by
  have eq := local_crossing G S hx
  have nn := tot_nonneg (xs := L) (fun l _ => lineCut_nonneg l x)
  omega

#print axioms crossing
#print axioms crossing_min
#print axioms local_crossing
#print axioms local_min

end OrchardDefect
