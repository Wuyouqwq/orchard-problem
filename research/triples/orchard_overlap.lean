import triples.orchard_incidence
import triples.orchard_deep_cut_scan

/- A primary row and a list of contributing secondary rows.
   The integer slopes may differ on the two sides of the primary.
   All overlap information is proved directly from the binary matrix. -/
namespace OrchardOverlap
open OrchardLosses (total total_add total_le total_eq total_const)
open OrchardIncidence (Matrix sum_sub sum_scale sum_nn one_row against load)
open OrchardDeepCut (numbers belongs)
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

variable {α β : Type} {i : α} {R : List α} {P : List β}
  {a : α → Int} {M : α → β → Int}

theorem restrict (h : Matrix (i::R) P a M) {S : List α} (hs : S.Sublist R) :
    Matrix (i::S) P a M := by
  have he := hs.cons_cons i
  exact ⟨h.nodup.sublist he, fun j hj => h.size j (he.subset hj),
    fun j hj => h.binary j (he.subset hj),
    fun j hj l hl => h.inter j (he.subset hj) l (he.subset hl)⟩

theorem two (h : Matrix (i::R) P a M) {j : α} (hj : j ∈ R) :
    a i+a j ≤ (P.length:Int)+9 := by
  have hi : i ∈ i::R := List.mem_cons_self
  have hj' := List.mem_cons_of_mem i hj
  have ne : i ≠ j := by rintro rfl; exact (List.nodup_cons.mp h.nodup).1 hj
  have hu := h.inter i hi j hj' ne
  have hw : total P (fun p => M i p+M j p) ≤ total P (fun p => 1+M i p*M j p) := by
    apply total_le
    intro p hp
    rcases h.binary i hi p hp with e|e <;> simp [e]
    exact (h.binary j hj' p hp).elim (by omega) (by omega)
  rw [total_add,total_add,total_const,h.size i hi,h.size j hj'] at hw
  omega

theorem three (h : Matrix (i::R) P a M) {j l : α} (hj : j ∈ R) (hl : l ∈ R)
    (ne : j ≠ l) : a i+a j+a l ≤ (P.length:Int)+27 := by
  have hi : i ∈ i::R := List.mem_cons_self
  have hj' := List.mem_cons_of_mem i hj
  have hl' := List.mem_cons_of_mem i hl
  have h₁ := h.inter i hi j hj' (by rintro rfl; exact (List.nodup_cons.mp h.nodup).1 hj)
  have h₂ := h.inter i hi l hl' (by rintro rfl; exact (List.nodup_cons.mp h.nodup).1 hl)
  have h₃ := h.inter j hj' l hl' ne
  have hw : total P (fun p => M i p+M j p+M l p) ≤
      total P (fun p => 1+M i p*M j p+M i p*M l p+M j p*M l p) := by
    apply total_le
    intro p hp
    rcases h.binary i hi p hp with e|e <;>
      rcases h.binary j hj' p hp with f|f <;>
      rcases h.binary l hl' p hp with g|g <;> simp [e,f,g]
  simp only [total_add,total_const,h.size i hi,h.size j hj',h.size l hl'] at hw
  omega

theorem integer_tangent (x u : Int) :
    2*u*x-u*(u+1) ≤ x*x-x := by
  have h : 0 ≤ (x-u)*(x-u-1) := by
    by_cases hh : x ≤ u
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact Int.mul_nonneg (by omega) (by omega)
  grind

/-- Lower-bound the ordered same-point pairs using slope 2u on
    the primary and 2v away from it. The right side counts pairs
    of distinct secondary rows, each sharing at most nine points. -/
theorem occupancy (h : Matrix (i::R) P a M) (u v : Int) (hu : u ≤ v) :
    2*v*total R a - 2*(v-u)*(9*(R.length:Int)) -
      (P.length:Int)*(v*(v+1)) + (v*(v+1)-u*(u+1))*a i ≤
    9*(R.length:Int)*((R.length:Int)-1) := by
  have hi : i ∈ i::R := List.mem_cons_self
  have hs : Matrix R P a M :=
    ⟨(List.nodup_cons.mp h.nodup).2,fun j hj => h.size j (List.mem_cons_of_mem _ hj),
      fun j hj => h.binary j (List.mem_cons_of_mem _ hj),
      fun j hj l hl => h.inter j (List.mem_cons_of_mem _ hj) l (List.mem_cons_of_mem _ hl)⟩
  let g := load R M (fun _ => 1)
  have hw : total P g = total R a := by
    have he := against P R M (fun _ => 1) (fun _ => 1)
    simp only [Int.one_mul] at he
    unfold g
    rw [he]
    exact total_eq R (fun j hj => hs.size j hj)
  have hy : total P (fun p => M i p*g p) ≤ (R.length:Int)*9 := by
    unfold g
    rw [against,← total_const]
    apply total_le
    intro j hj
    rw [Int.one_mul]
    exact h.inter i hi j (List.mem_cons_of_mem _ hj)
      (by rintro rfl; exact (List.nodup_cons.mp h.nodup).1 hj)
  have h₂ : total P (fun p => g p*g p) ≤
      total R (fun j => 9*(R.length:Int)+(a j-9)) := by
    change total P (fun p => g p*load R M (fun _ => 1) p) ≤ _
    rw [against]
    apply total_le
    intro j hj
    have hb := one_row hs (w:=fun _ => 1) (fun _ _ => by decide) j hj
    rw [total_const,Int.mul_one,Int.mul_one] at hb
    rw [Int.one_mul]
    exact Int.le_trans (Int.le_of_eq (total_eq P (fun p _ => Int.mul_comm (g p) (M j p)))) hb
  have h₃ : total P (fun p => 2*v*g p-2*(v-u)*(M i p*g p)-v*(v+1)+
      (v*(v+1)-u*(u+1))*M i p) ≤ total P (fun p => g p*g p-g p) := by
    apply total_le
    intro p hp
    rcases h.binary i hi p hp with e|e
    · simp only [e,Int.zero_mul,Int.mul_zero,Int.sub_zero,Int.add_zero]
      exact integer_tangent _ _
    rw [e]
    have := integer_tangent (g p) u
    grind
  have hi' := Int.mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*(v-u) by omega)
  rw [total_add,sum_sub,total_const,total_const] at h₂
  rw [total_add,sum_sub,sum_sub,sum_scale,sum_scale,total_const,sum_scale,
    h.size i hi,sum_sub,hw] at h₃
  grind


/-- All active rows have size at least d. One row costs at most cap.
    In a family of at least two rows, the preceding three-row bound
    allows the cheaper affine estimate up to size k+27-d. -/
structure Tariff where
  d : Int
  base : Int
  slope : Int
  cap : Int

namespace Tariff
variable (t : Tariff)
def u (m q : Int) := 9*q/m
def v (n m q : Int) := (t.d-9)*q/(n-m)
def spare (n m q : Int) :=
  let x := u m q
  let y := t.v n m q
  9*q*(q-1)+m*x*(x+1)+(n-m)*y*(y+1)-18*q*x-2*y*(t.d-9)*q

def level (n m q : Int) : Bool :=
  let y := t.v n m q
  let D := t.spare n m q
  decide (u m q ≤ y ∧ 0 < y ∧
    (D < 0 ∨ (q < 32 ∧ t.base*q+t.slope*(D/(2*y)) ≤ t.cap)))

def valid (n m : Int) : Bool :=
  decide (0 ≤ t.slope ∧ 0 ≤ t.cap) &&
  (decide (n-m+27 < 2*t.d) || (numbers 2 32).all (t.level n m))

theorem price {n m : Int} (h : Matrix (i::R) P a M) (hn : (P.length:Int) = n)
    (hm : a i = m) (hmin : ∀ j ∈ R, t.d ≤ a j)
    (ht : t.level n m R.length = true) (hs : 0 ≤ t.slope) :
    R.length < 32 ∧ t.base*R.length+t.slope*(total R a-t.d*R.length) ≤ t.cap := by
  let q : Int := R.length
  let x := u m q
  let y := t.v n m q
  let z := total R a-t.d*q
  have hz : 0 ≤ z := by
    have hh := total_le R (f:=fun _ => t.d) hmin
    rw [total_const,Int.mul_comm] at hh
    exact Int.sub_nonneg.mpr hh
  obtain ⟨hu,hv,hd⟩ := of_decide_eq_true ht
  have hh := occupancy h x y hu
  rw [hn,hm] at hh
  have he : z*(2*y) ≤ t.spare n m q := by
    unfold spare
    change 2*y*total R a-2*(y-x)*(9*q)-n*(y*(y+1))+
        (y*(y+1)-x*(x+1))*m ≤ 9*q*(q-1) at hh
    change (total R a-t.d*q)*(2*y) ≤ 9*q*(q-1)+m*x*(x+1)+
        (n-m)*y*(y+1)-18*q*x-2*y*(t.d-9)*q
    grind
  have hy : 0 < 2*y := by change 0 < y at hv; omega
  have hp := Int.le_trans (Int.mul_nonneg hz (Int.le_of_lt hy)) he
  obtain ⟨hr,hb⟩ := hd.resolve_left (Int.not_lt.mpr hp)
  have hx := Int.mul_le_mul_of_nonneg_left ((Int.le_ediv_iff_mul_le hy).mpr he)
    hs
  exact ⟨by omega, Int.le_trans (Int.add_le_add_left hx _) hb⟩

theorem bound {n m : Int} {cost : α → Int} (h : Matrix (i::R) P a M)
    (hn : (P.length:Int) = n) (hm : a i = m) (ht : t.valid n m = true)
    (hmin : ∀ j ∈ R, t.d ≤ a j)
    (pay : ∀ j ∈ R, a j ≤ n-m+9 → cost j ≤ t.cap ∧
      (a j ≤ n-m+27-t.d → cost j ≤ t.base+t.slope*(a j-t.d))) :
    total R cost ≤ t.cap := by
  obtain ⟨hs,hk⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hslope,hcap⟩ := of_decide_eq_true hs
  by_cases hl : R.length < 2
  · match R with
    | [] => simpa [total] using hcap
    | [j] =>
      have hu := two h (j:=j) List.mem_cons_self
      simpa [total] using (pay j List.mem_cons_self (by omega)).1
    | _::_::_ => simp at hl; omega
  have hx : ∀ j ∈ R, a j ≤ n-m+27-t.d := by
    intro j hj
    obtain ⟨l,hl',ne⟩ : ∃ l ∈ R, j ≠ l := by
      match R with
      | [] => contradiction
      | [_] => simp at hl
      | b::c::L =>
        by_cases hb : j = b
        · subst j
          have hd := (List.nodup_cons.mp (List.nodup_cons.mp h.nodup).2).1
          exact ⟨c,by simp,by rintro rfl; simp at hd⟩
        exact ⟨b,by simp,hb⟩
    have := three h hj hl' ne
    have := hmin l hl'
    omega
  have he : 2*t.d ≤ n-m+27 := by
    match R with
    | [] => simp at hl
    | j::_ =>
      have := hx j List.mem_cons_self
      have := hmin j List.mem_cons_self
      omega
  have hv := (Bool.or_eq_true_iff.mp hk).resolve_left (by
    intro h'
    have := of_decide_eq_true h'
    omega)
  have hr : R.length < 32 := by
    apply Nat.lt_of_not_le
    intro hh
    let S := R.take 32
    have hlen : S.length = 32 := by unfold S; rw [List.length_take]; omega
    have ht' := List.all_eq_true.mp hv (S.length:Int) (belongs (by omega) (by omega))
    have hp := t.price (restrict h (List.take_sublist 32 R)) hn hm
      (fun j hj => hmin j (List.mem_of_mem_take hj)) ht' hslope
    have hsmall : S.length < 32 := hp.1
    omega
  have hz := List.all_eq_true.mp hv (R.length:Int) (belongs (by omega) (by omega))
  have hq := (t.price h hn hm hmin hz hslope).2
  have hbill : total R cost ≤ total R (fun j => t.base+t.slope*(a j-t.d)) := by
    apply total_le
    intro j hj
    have := two h hj
    exact (pay j hj (by omega)).2 (hx j hj)
  rw [total_add,total_const,sum_scale,sum_sub,total_const,Int.mul_comm _ t.base,
    Int.mul_comm _ t.d] at hbill
  exact Int.le_trans hbill hq

end Tariff
end OrchardOverlap
#print axioms OrchardOverlap.two
#print axioms OrchardOverlap.three
#print axioms OrchardOverlap.occupancy
#print axioms OrchardOverlap.Tariff.bound
