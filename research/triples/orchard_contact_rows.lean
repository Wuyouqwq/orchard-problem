import triples.orchard_contact_data

namespace OrchardCompare
open OrchardNear (numbers belongs)
set_option maxHeartbeats 460000000
set_option maxRecDepth 80000

def transfer (r : Row) (n : Int) :=
  zeroOK n r && decide (budget 205 r r.first ≤ budget n r r.first ∧
    budget 205 r r.second ≤ budget n r r.second ∧
    budget 205 r (late r) ≤ budget n r (late r))

def ok (r : Row) :=
  (numbers 204 206).all (transfer r) &&
    check r r.first 0 && check r r.second (r.first.hi+1) && valid r.l (late r) &&
    decide (-(cost r (late r)*(r.second.hi+1)) < budget 205 r (late r))

theorem checked : rows.all ok = true := by decide +kernel

def covers (m : Int) :=
  (numbers 0 (4-m%2)).all (fun t => rows.any (fun r => r.m == m && r.kind == t))

theorem covered : (numbers 120 127).all covers = true := by decide +kernel

theorem choose {m t : Int} (hl : 120 ≤ m) (hu : m ≤ 127)
    (ht : 0 ≤ t) (hq : t ≤ 4-m%2) :
    ∃ r ∈ rows, r.m=m ∧ r.kind=t := by
  have hx := List.all_eq_true.mp (List.all_eq_true.mp covered m (belongs hl hu)) t (belongs ht hq)
  obtain ⟨r,hr,hh⟩ := List.any_eq_true.mp hx
  simpa using (show ∃ r ∈ rows, (r.m == m && r.kind == t) = true from ⟨r,hr,hh⟩)

end OrchardCompare
#print axioms OrchardCompare.checked
#print axioms OrchardCompare.choose
