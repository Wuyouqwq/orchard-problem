import triples.orchard_incidence

/- A part can stand for one connected piece or for all vertices in
   one label class. The two partitions need agree only on their total.
   The label capacities and the finite inequalities on the two
   potential functions are external inputs. -/
namespace OrchardFan
open OrchardLosses (total total_le)
open OrchardIncidence (cons_sum)
set_option maxHeartbeats 5000000

structure Part where
  v : Int
  j : Int

structure Rule where
  possible : Part → Prop
  ceiling : Int
  expand : Bool

structure Batch where
  rule : Rule
  pieces : List Part
  classes : List Part

def fee (p : Int) (x : Part) := 4*p*(x.j-6)+288
def value (p : Int) (b : Batch) : Int :=
  96*total b.pieces Part.v - total b.pieces (fee p)
def income (stock : List Batch) (p : Int) : Int := total stock (value p)

def Uses (r : Rule) (xs : List Part) : Prop :=
  ∀ x ∈ xs, 0 ≤ x.v ∧ r.possible x

def Legal (b : Batch) (L : Int) : Prop :=
  Uses b.rule b.pieces ∧ total b.pieces Part.v ≤ b.rule.ceiling ∧
  (b.rule.expand = true →
    Uses b.rule b.classes ∧ total b.classes Part.v = total b.pieces Part.v ∧
    (0 < total b.pieces Part.v →
      6*total b.pieces Part.v + 6*total b.classes Part.j + 18 ≤ L))

/-- One-step lower bounds. A finite implementation needs only the
    smallest possible j for each positive part size, since both prices
    are increasing in j. -/
def Potential (r : Rule) (cost : Part → Int) (f : Int → Int) : Prop :=
  f 0 = 0 ∧ ∀ (x : Part) (s : Int), 0 ≤ x.v → r.possible x →
    0 ≤ s → s+x.v ≤ r.ceiling → f (s+x.v) ≤ f s + cost x

def Quote (r : Rule) (U p cap : Int) : Prop :=
  ∃ fees labels : Int → Int, Potential r (fee p) fees ∧
    (r.expand = true → Potential r Part.j labels) ∧
    ∀ v : Int, 0 ≤ v → v ≤ r.ceiling →
      (r.expand = true → 0 < v → 6*v+6*labels v+18 ≤ U) →
      96*v-fees v ≤ cap

def Limit (stock : List Batch) (U p cap : Int) : Prop :=
  ∃ cost : Batch → Int, (∀ b ∈ stock, Quote b.rule U p (cost b)) ∧ total stock cost ≤ cap

theorem addPart {r : Rule} {cost : Part → Int} {f : Int → Int}
    (h : Potential r cost f) (xs : List Part) (hx : Uses r xs)
    (hu : total xs Part.v ≤ r.ceiling) :
    0 ≤ total xs Part.v ∧ f (total xs Part.v) ≤ total xs cost := by
  induction xs with
  | nil => simp [total,h.1]
  | cons x xs ih =>
    obtain ⟨hv,hp⟩ := hx x List.mem_cons_self
    rw [cons_sum] at hu
    have h₁ : Uses r xs := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    obtain ⟨hn,h₂⟩ := ih h₁ (by omega)
    have h₃ := h.2 x (total xs Part.v) hv hp hn (by omega)
    rw [cons_sum,cons_sum,Int.add_comm x.v]
    omega

theorem single {b : Batch} {L U p cap : Int} (hl : Legal b L)
    (hu : L ≤ U) (hq : Quote b.rule U p cap) : value p b ≤ cap := by
  obtain ⟨fees,labels,hf,hj,hh⟩ := hq
  obtain ⟨hv,hc,he⟩ := hl
  obtain ⟨hn,hs⟩ := addPart hf _ hv hc
  have ha : b.rule.expand = true → 0 < total b.pieces Part.v →
      6*total b.pieces Part.v + 6*labels (total b.pieces Part.v) + 18 ≤ U := by
    intro h hpos
    obtain ⟨hx,hy,hz⟩ := he h
    have h' := (addPart (hj h) _ hx (by omega)).2
    rw [hy] at h'
    have := hz hpos
    omega
  have := hh _ hn hc ha
  unfold value
  omega

theorem bound {stock : List Batch} {L U p cap : Int}
    (hl : ∀ b ∈ stock, Legal b L) (hu : L ≤ U) (h : Limit stock U p cap) :
    income stock p ≤ cap := by
  obtain ⟨cost,hc,ht⟩ := h
  exact Int.le_trans (total_le stock (fun b hb => single (hl b hb) hu (hc b hb))) ht

end OrchardFan
#print axioms OrchardFan.addPart
#print axioms OrchardFan.bound
