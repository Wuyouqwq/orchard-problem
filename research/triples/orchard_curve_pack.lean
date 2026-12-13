import triples.orchard_fan_pack

/- The price law after removing pieces of size at most seven.
   Use OrchardFan's original feasibility and potential conditions. -/
namespace OrchardCurve
open OrchardFan (Part Rule Batch Legal Potential addPart)
open OrchardLosses (total total_le)
set_option maxHeartbeats 5000000

def fee (p : Int) (x : Part) := 4*p*(x.j-9)+672
def value (p : Int) (b : Batch) : Int :=
  96*total b.pieces Part.v - total b.pieces (fee p)
def income (stock : List Batch) (p : Int) : Int := total stock (value p)

def Quote (r : Rule) (U p cap : Int) : Prop :=
  ∃ fees labels : Int → Int, Potential r (fee p) fees ∧
    (r.expand = true → Potential r Part.j labels) ∧
    ∀ v : Int, 0 ≤ v → v ≤ r.ceiling →
      (r.expand = true → 0 < v → 6*v+6*labels v+18 ≤ U) →
      96*v-fees v ≤ cap

def Limit (stock : List Batch) (U p cap : Int) : Prop :=
  ∃ cost : Batch → Int, (∀ b ∈ stock, Quote b.rule U p (cost b)) ∧ total stock cost ≤ cap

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

end OrchardCurve
#print axioms OrchardCurve.single
#print axioms OrchardCurve.bound
