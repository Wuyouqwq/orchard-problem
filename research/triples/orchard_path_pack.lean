import triples.orchard_path_data

/- A class contains one or more pieces. Summing first within the
   class keeps the joint restriction on two different class sizes. -/
namespace OrchardPath
open OrchardCurve (fee value income Limit)
open OrchardFan (Part Batch Legal Uses Potential addPart)
open OrchardLosses (total total_le)
open OrchardIncidence (cons_sum)
set_option maxHeartbeats 5000000

structure Group where
  vertices : Int
  labels : Int
  batch : Batch

def weight (g : Group) := g.vertices+g.labels+3
def amount (g : Group) := value 48 g.batch
def pairwise (S : Int) (x y : Group) := x.vertices+y.vertices ≤ S

/-- A certificate uses a per-piece potential inside each class
    and a second potential indexed by budget and largest allowed size.
    These finite tables and the geometric label hypotheses are external. -/
structure Book where
  allowed : Group → Prop
  cost : Int → Int
  best : Int → Int → Int

namespace Book
variable (t : Book) {A S L U : Int}

def Correct (t : Book) (A S U cap : Int) : Prop :=
  (∀ x, t.allowed x → 8 ≤ x.vertices ∧ 0 ≤ x.labels ∧
    ∃ f : Int → Int, Potential x.batch.rule (fee 48) f ∧
      96*x.vertices-f x.vertices ≤ t.cost x.vertices) ∧
  (∀ r b : Int, 0 ≤ r → r ≤ U → 0 ≤ b → b ≤ A → 0 ≤ t.best r b) ∧
  (∀ (x : Group) (r b : Int), t.allowed x → x.vertices ≤ b → b ≤ A →
    weight x ≤ r → r ≤ U →
    t.cost x.vertices + t.best (r-weight x) (min b (max 0 (S-x.vertices))) ≤
      t.best r b) ∧
  t.best U A ≤ cap

def Admissible (x : Group) :=
  t.allowed x ∧ Uses x.batch.rule x.batch.pieces ∧
  total x.batch.pieces Part.v = x.vertices ∧ x.vertices ≤ x.batch.rule.ceiling

theorem sum {cap : Int} (hc : t.Correct A S U cap) (xs : List Group)
    (hx : ∀ x ∈ xs, t.Admissible x) (hs : xs.Pairwise (pairwise S)) :
    ∀ r b : Int, 0 ≤ r → r ≤ U → 0 ≤ b → b ≤ A →
      (∀ x ∈ xs, x.vertices ≤ b) → total xs weight ≤ r →
      total xs amount ≤ t.best r b := by
  obtain ⟨ha,hzero,hstep,_⟩ := hc
  induction xs with
  | nil =>
    intro r b h₀ h₁ h₂ h₃ _ _
    simpa [total] using hzero r b h₀ h₁ h₂ h₃
  | cons x xs ih =>
    intro r b h₀ h₁ h₂ h₃ hb hw
    obtain ⟨hpx,hp⟩ := List.pairwise_cons.mp hs
    obtain ⟨hai,hu,hv,hce⟩ := hx x List.mem_cons_self
    obtain ⟨hn,hj,f,hf,hc⟩ := ha x hai
    have hxs : ∀ y ∈ xs, t.Admissible y := fun y hy => hx y (List.mem_cons_of_mem x hy)
    have hpos : 0 ≤ total xs weight := by
      apply OrchardIncidence.sum_nn
      intro y hy
      obtain ⟨hn',hj',_⟩ := ha y (hxs y hy).1
      unfold weight
      omega
    have hm : amount x ≤ t.cost x.vertices := by
      have ht := (addPart hf _ hu (hv ▸ hce)).2
      rw [hv] at ht
      unfold amount value
      rw [hv]
      omega
    rw [cons_sum] at hw
    rw [cons_sum]
    have h₄ : 0 ≤ weight x := by unfold weight; omega
    have hw' := hstep x r b hai (hb x List.mem_cons_self) h₃ (by omega) h₁
    have ht := ih hxs hp (r-weight x) (min b (max 0 (S-x.vertices)))
      (by omega) (by omega) (by omega) (by omega) (by
        intro y hy
        have := hb y (List.mem_cons_of_mem x hy)
        have hxy := hpx y hy
        unfold pairwise at hxy
        omega) (by omega)
    omega

end Book

/-- The first option covers unrestricted pricing and complete pairs.
    The second option uses the disjoint expansions of individual classes.
    L and U are in ordered triple units. -/
def Priced (A S I L U cap : Int) : Prop :=
  (∃ stock : List Batch, I = income stock 48 ∧ (∀ b ∈ stock, Legal b L) ∧
      Limit stock U 48 cap) ∨
  (∃ (t : Book) (xs : List Group), I = total xs amount ∧ 0 ≤ A ∧
    (∀ x ∈ xs, t.Admissible x ∧ x.vertices ≤ A) ∧ xs.Pairwise (pairwise S) ∧
    6*total xs weight ≤ L ∧ t.Correct A S (U/6) cap)

theorem priced {A S I L U cap : Int} (hp : Priced A S I L U cap)
    (hl : 0 ≤ L) (hu : L ≤ U) : I ≤ cap := by
  rcases hp with ⟨stock,rfl,hb,hq⟩ | ⟨t,xs,rfl,ha,hx,hs,hw,hc⟩
  · exact OrchardCurve.bound hb hu hq
  exact Int.le_trans (t.sum hc xs (fun x hx' => (hx x hx').1) hs (U/6) A
    (by omega) (by omega) ha (by omega) (fun x hx' => (hx x hx').2) (by omega))
    hc.2.2.2

end OrchardPath
#print axioms OrchardPath.Book.sum
#print axioms OrchardPath.priced
