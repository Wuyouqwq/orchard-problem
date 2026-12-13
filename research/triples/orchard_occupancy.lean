import triples.orchard_reduction
import triples.orchard_mesh_data

/- Integer column counts near the small end of the mesh. No enumeration
   of incidence matrices or orders is used. -/
namespace OrchardOccupancy
open OrchardIncidence
open OrchardLosses
open OrchardRange (Profile Band pay)
open OrchardMesh (profiles)
variable {α β : Type} {C : List α} {P : List β} {m : α → β → Int} {a : α → Int}
set_option maxHeartbeats 24000000

theorem column_count (h : Matrix C P a m) (r : Int) :
    2*r*total C a ≤ (P.length:Int)*(r*(r+1)) + 9*C.length*((C.length:Int)-1) := by
  let l := load C m (fun _ => 1)
  have h₁ : total P l = total C a := by
    have h' := against P C m (fun _ => 1) (fun _ => 1)
    simp only [Int.one_mul] at h'
    unfold l
    rw [h']
    exact total_eq C (fun i hi => h.size i hi)
  have h₂ : total P (fun p => l p*l p) ≤
      total C (fun i => a i + (9*C.length-9:Int)) := by
    change total P (fun p => l p * load C m (fun _ => 1) p) ≤ _
    rw [against]
    apply total_le
    intro i hi
    have hb := one_row h (w:=fun _ => 1) (fun _ _ => by decide) i hi
    rw [total_const] at hb
    rw [Int.one_mul]
    refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans hb ?_)
    · apply total_eq
      intro p _
      exact Int.mul_comm _ _
    · omega
  have h₃ : 0 ≤ total P (fun p => l p*l p-(2*r+1)*l p+r*(r+1)) := by
    apply sum_nn
    intro p _
    rw [show l p*l p-(2*r+1)*l p+r*(r+1) = (l p-r)*(l p-r-1) by grind]
    by_cases hs : r < l p
    · exact Int.mul_nonneg (by omega) (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  rw [total_add,total_const] at h₂
  rw [total_add,sum_sub,sum_scale,total_const,h₁] at h₃
  rw [Int.add_mul (2*r),Int.one_mul] at h₃
  rw [show (C.length:Int)*(9*C.length-9)=9*C.length*((C.length:Int)-1) by grind] at h₂
  omega

def row : Band := ⟨205,206,0,0,0,75,0,0,1800,-8334⟩

def Small {n : Int} (F : Family n) : Prop :=
  ∃ f : F.α → Profile,
    (∀ i ∈ F.C, f i ∈ profiles ∧ (f i).a = F.a i ∧ 42 ≤ F.a i ∧ F.a i ≤ 75) ∧
    250000*7623 ≤ total F.C (fun i => pay row (f i))

theorem fees : profiles.all (fun z => decide (z.a ≤ 75 →
    pay row z ≤ 250000*(69*(z.a-42)+24))) = true := by decide +kernel

def cap (j : Int) := min (75*j) (min (206+9*j*(j-1)/2) (309+9*j*(j-1)/4))

theorem tiny : (List.range 11).all (fun j => decide
    (69*(cap j-42*j)+24*j < 7623)) = true := by decide +kernel

theorem eleven {n : Int} {F : Family n} (h : Small F) (hn : n ≤ 206) :
    11 ≤ (F.C.length:Int) := by
  obtain ⟨f,hf,hp⟩ := h
  have he : total F.C (fun i => pay row (f i)) ≤
      total F.C (fun i => 250000*(69*(F.a i-42)+24)) := by
    apply total_le
    intro i hi
    obtain ⟨hm,ha,_,hu⟩ := hf i hi
    rw [← ha]
    exact of_decide_eq_true (List.all_eq_true.mp fees _ hm) (by omega)
  rw [sum_scale,total_add,sum_scale,sum_sub,total_const,total_const] at he
  have h₁ := column_count F.matrix 1
  have h₂ := column_count F.matrix 2
  have h₃ := total_le F.C (g:=fun _ => 75) (fun i hi => (hf i hi).2.2.2)
  rw [total_const] at h₃
  have hn' := F.size
  have hc : total F.C F.a ≤ cap F.C.length := by unfold cap; omega
  by_cases h' : F.C.length < 11
  · have := of_decide_eq_true (List.all_eq_true.mp tiny _ (List.mem_range.mpr h'))
    omega
  omega

theorem start {n : Int} {F : Family n} {w : F.α → Int} {c T : Int} (h : Small F)
    (hn : n ≤ 206) (hw : Certificate F.C F.a w n c T) : 31000*c ≤ T := by
  have hj := eleven h hn
  obtain ⟨f,hf,_⟩ := h
  have hc := hw.scale
  by_cases ht : T < 31000*c
  · have hs : total F.C (fun _ => 1000*c) ≤ total F.C (fun i => 3*w i) := by
      apply total_le
      intro i hi
      have hv := (hw.values i hi).2
      have ha := (hf i hi).2.2.1
      have hb := Int.mul_nonneg (show 0 ≤ F.a i-42 by omega) (show 0 ≤ c by omega)
      apply Int.le_of_mul_le_mul_left _ (show 0 < F.a i-9 by omega)
      have he : (F.a i-9)*(3*w i) = 3*((F.a i-9)*w i) := by grind
      have hd : (F.a i-9)*(1000*c) = 1000*F.a i*c-9000*c := by grind
      rw [Int.sub_mul] at hb
      rw [Int.mul_assoc 1000] at hd hv
      omega
    rw [total_const,sum_scale] at hs
    have hh := Int.mul_le_mul_of_nonneg_right hj (show 0 ≤ 1000*c by omega)
    have := hw.fixed
    omega
  omega

end OrchardOccupancy
#print axioms OrchardOccupancy.column_count
#print axioms OrchardOccupancy.eleven
#print axioms OrchardOccupancy.start
