import triples.orchard_pencil_rank

/- The third coordinate is κ - x - y. A shift preserving the
   residual relation on ordered pairs preserves it after permuting
   all three coordinates. Only real three-torsion can survive. -/
namespace OrchardPencil
open OrchardLosses
set_option maxHeartbeats 3000000

section
variable {G : Type} [Lean.Grind.IntModule G] {R : G → G → Prop}
  {κ a b : G}

structure Residual (R : G → G → Prop) (κ : G) : Prop where
  swap : ∀ x y, R x y → R y x
  third : ∀ x y, R x y → R x (κ-x-y)
  regular : ∃ x y z, x ≠ z ∧ R x y ∧ R z y ∧
    (∀ w, R x w → w=y ∨ w=z) ∧ (∀ w, R z w → w=y ∨ w=x)

def Period (R : G → G → Prop) (a b : G) : Prop :=
  ∀ x y, R x y ↔ R (x+a) (y+b)

theorem vertical (h : Residual R κ) (hp : Period R 0 b) : b=0 := by
  obtain ⟨x,y,z,hne,hx,hz,h₁,h₂⟩ := h.regular
  have hl := (hp x y).mp hx
  have hr := (hp z y).mp hz
  rw [show x+0=x by grind] at hl
  rw [show z+0=z by grind] at hr
  have := h₁ _ hl
  have := h₂ _ hr
  grind

theorem Period.sub {c d : G} (h : Period R a b) (h' : Period R c d) :
    Period R (a-c) (b-d) := by
  intro x y
  rw [h' (x+(a-c)) (y+(b-d)), show x+(a-c)+c=x+a by grind,
      show y+(b-d)+d=y+b by grind]
  exact h x y

theorem Period.swap (hp : Period R a b) (h : Residual R κ) : Period R b a := by
  intro x y
  exact ⟨fun hz => h.swap _ _ ((hp y x).mp (h.swap _ _ hz)),
         fun hz => h.swap _ _ ((hp y x).mpr (h.swap _ _ hz))⟩

theorem Period.third (hp : Period R a b) (h : Residual R κ) :
    Period R a (-a-b) := by
  intro x y
  have hf (p q : G) : R p q ↔ R p (κ-p-q) := by
    refine ⟨h.third p q,fun hz => ?_⟩
    have h₁ := h.third _ _ hz
    rwa [show κ-p-(κ-p-q)=q by grind] at h₁
  rw [hf x y, hp x (κ-x-y), hf (x+a) (y+(-a-b)),
    show κ-(x+a)-(y+(-a-b))=κ-x-y+b by grind]

theorem stabilizer (h : Residual R κ) (hp : Period R a b) :
    a=b ∧ a+a+a=0 := by
  have h₁ : b-(-a-b)=0 := by
    have hz := hp.sub (hp.third h)
    rw [show a-a=0 by grind] at hz
    exact vertical h hz
  have h₂ : a-(-b-a)=0 := by
    have zp := hp.swap h
    have hz := zp.sub (zp.third h)
    rw [show b-b=0 by grind] at hz
    exact vertical h hz
  grind

/-- Two given ordered grid endpoints fix the differences of
    the original pair. The original pair fixes both reflectors. -/
theorem recover {p q p' q' x y x' y' : G}
    (hx : x=κ-a-p) (hy : y=κ-b-q) (hx' : x'=κ-a-p') (hy' : y'=κ-b-q') :
    p'=p+(x-x') ∧ q'=q+(y-y') ∧ a=κ-p-x ∧ b=κ-q-y := by
  grind

end

section
variable {α β : Type}

def box (A : List α) (B : List β) := A.flatMap (fun a => B.map (fun b => (a,b)))

theorem in_box {A : List α} {B : List β} {a : α} {b : β} :
    (a,b) ∈ box A B ↔ a ∈ A ∧ b ∈ B := by
  simp [box]

theorem size_box (A : List α) (B : List β) : (box A B).length = A.length*B.length := by
  induction A with
  | nil => simp [box]
  | cons a as ih =>
    unfold box at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih]
    grind

/-- There are two readings per gap. For fixed labels and a
    positive split, the intersection index runs through at most
    six possibilities. The label list need not be reduced. -/
structure Codes (L : List Int) (A : List α) (t : Int) : Prop where
  lower : ∀ i ∈ L, 2 ≤ i
  readings : ∀ i : Int, 2 ≤ i → i < t →
    ∃ R : List (α × Fin (i-1).toNat × Fin 6),
      R.Nodup ∧ (∀ x ∈ R, x.1 ∈ A) ∧ (R.length:Int) = 2*atCost L i

theorem from_codes {L : List Int} {A : List α} {t : Int} (h : Codes L A t) :
    Bins L (3*A.length) t := by
  refine ⟨h.lower, ?_⟩
  intro i hi ht
  obtain ⟨R,hn,ha,hR⟩ := h.readings i hi ht
  have hp : R ⊆ box A (box (List.finRange (i-1).toNat) (List.finRange 6)) := by
    rintro ⟨a,b,c⟩ hx
    exact in_box.mpr ⟨ha _ hx, in_box.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩⟩
  have hq := hn.length_le_of_subset hp
  rw [size_box,size_box,List.length_finRange,List.length_finRange] at hq
  have hw : (R.length:Int) ≤ ((A.length*((i-1).toNat*6):Nat):Int) := by omega
  simp only [Int.natCast_mul, show ((6:Nat):Int) = 6 by rfl, Int.toNat_of_nonneg (by omega : 0 ≤ i-1)] at hw
  grind

theorem grid_bins {L : List Int} {X : List α} {t : Int} (h : Codes L X t) :
    Bins L (3*X.length) t := from_codes h

theorem rank_bins {L : List Int} {X : List α} {I : List β} {t : Int}
    (h : Codes L (box X (box I (box I (List.finRange 4)))) t) :
    Bins L (12*X.length*I.length*I.length) t := by
  have hs := from_codes h
  rw [size_box,size_box,size_box,List.length_finRange] at hs
  simp only [Int.natCast_mul,show ((4:Nat):Int) = 4 by rfl] at hs
  rwa [show 3*(X.length*(I.length*(I.length*4)):Int)=
    12*X.length*I.length*I.length by grind] at hs
end
end OrchardPencil
#print axioms OrchardPencil.stabilizer
#print axioms OrchardPencil.recover
#print axioms OrchardPencil.grid_bins
#print axioms OrchardPencil.rank_bins
