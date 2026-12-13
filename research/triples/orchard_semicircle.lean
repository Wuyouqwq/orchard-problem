import triples.orchard_reflect

/- A nonconstant cyclic projection of the pivot set cannot fit
   inside any open semicircle. Labels are rotated to [0,L] mod q. -/
namespace OrchardSemicircle
open OrchardLosses OrchardReflect
set_option maxHeartbeats 1800000

variable {G : Type} [Lean.Grind.IntModule G] [DecidableEq G]

def sum (κ : G) (φ : G → Int) (a b : G) :=
  φ a + φ b + φ (R κ a b)

omit [Lean.Grind.IntModule G] [DecidableEq G] in
theorem separate {A B C : List G} (hb : B.Nodup) (hc : C.Nodup)
    (hs : B ⊆ A) (ht : C ⊆ A) (hd : ∀ x ∈ B, x ∉ C) :
    (B.length : Int) + C.length ≤ A.length := by
  have hn := List.nodup_append.mpr ⟨hb, hc, by
    intro x hx y hy h
    subst y
    exact hd x hx hy⟩
  have hh : B ++ C ⊆ A := by
    intro z hz
    exact (List.mem_append.mp hz).elim (fun h => hs h) (fun h => ht h)
  have h := hn.length_le_of_subset hh
  rw [List.length_append] at h
  omega

omit [Lean.Grind.IntModule G] [DecidableEq G] in
theorem noThree {A B C D : List G} {φ : G → Int} {t u v : Int}
    (hb : B.Nodup) (hc : C.Nodup) (hd : D.Nodup)
    (hs : B ⊆ A) (ht : C ⊆ A) (hr : D ⊆ A)
    (hx : ∀ z ∈ B, φ z = t) (hy : ∀ z ∈ C, φ z = u) (hz : ∀ z ∈ D, φ z = v)
    (hi : t ≠ u) (hj : t ≠ v) (hk : u ≠ v) :
    (B.length : Int) + C.length + D.length ≤ A.length := by
  have hn := List.nodup_append.mpr ⟨hb, hc, by
    intro x h y h' he
    subst y
    exact hi ((hx x h).symm.trans (hy x h'))⟩
  have hh : B ++ C ⊆ A := by
    intro z h
    exact (List.mem_append.mp h).elim (fun hh => hs hh) (fun hh => ht hh)
  have hu := separate hn hd hh hr (by
    intro x h h'
    rcases List.mem_append.mp h with he | he
    · exact hj ((hx x he).symm.trans (hz x h'))
    · exact hk ((hy x he).symm.trans (hz x h')))
  rw [List.length_append] at hu
  omega

def common (A : List G) (κ x y : G) :=
  A.filter (fun z => decide (R κ x z ∈ A ∧ R κ y z ∈ A))

theorem in_common {A : List G} {κ x y z : G} :
    z ∈ common A κ x y ↔ z ∈ A ∧ R κ x z ∈ A ∧ R κ y z ∈ A := by
  simp [common]

theorem large (A : List G) (κ x y : G) :
    (A.length : Int) ≤ (common A κ x y).length + failures A κ x + failures A κ y := by
  let f := fun z => decide (R κ x z ∈ A ∧ R κ y z ∈ A)
  have he : (A.length : Int) ≤ row f A + failures A κ x + failures A κ y := by
    unfold failures loss
    rw [row_ones, row_ones, row_ones, ← total_add, ← total_add]
    have h := total_const A 1
    rw [Int.mul_one] at h
    rw [← h]
    apply total_le
    intro z _
    by_cases hx : R κ x z ∈ A <;> by_cases hy : R κ y z ∈ A <;> simp [f, hx, hy]
  exact he

theorem successes (A : List G) (κ x : G) :
    (A.length : Int) = (common A κ x x).length + failures A κ x := by
  have he := (List.filter_append_perm (fun z => decide (R κ x z ∈ A)) A).length_eq
  rw [List.length_append] at he
  simp [common, failures, loss, row]
  omega

theorem extremes {A : List G} {κ x y : G} {φ : G → Int} {q L : Int}
    (hx : x ∈ A) (hy : y ∈ A) (ex : φ x=0) (ey : φ y=L) (hl : 2*L < q)
    (ha : ∀ z ∈ A, 0 ≤ φ z ∧ φ z ≤ L)
    (hs : ∀ a ∈ A, ∀ b ∈ A, R κ a b ∈ A →
      ∀ c ∈ A, ∀ d ∈ A, R κ c d ∈ A → q ∣ sum κ φ a b - sum κ φ c d)
    {z : G} (hz : z ∈ common A κ x y) :
    φ (R κ x z) = L ∧ φ (R κ y z) = 0 := by
  obtain ⟨hz,h₁,h₂⟩ := in_common.mp hz
  have h := hs y hy z hz h₂ x hx z hz h₁
  have hv := ha _ h₁
  have hw := ha _ h₂
  unfold sum at h
  by_cases he : 0 < φ y + φ z + φ (R κ y z) - (φ x + φ z + φ (R κ x z))
  · have hh := Int.le_of_dvd he h
    omega
  · omega

theorem block {A : List G} {κ x y : G} {φ : G → Int} {q L d : Int}
    (hn : A.Nodup) (hx : x ∈ A) (hy : y ∈ A) (ex : φ x=0) (ey : φ y=L)
    (hl : 2*L < q) (hp : 0 < L) (ha : ∀ z ∈ A, 0 ≤ φ z ∧ φ z ≤ L)
    (hs : ∀ a ∈ A, ∀ b ∈ A, R κ a b ∈ A →
      ∀ c ∈ A, ∀ v ∈ A, R κ c v ∈ A → q ∣ sum κ φ a b - sum κ φ c v)
    (hd : 3*d < (A.length : Int)) (hx' : failures A κ x ≤ d)
    (hy' : failures A κ y ≤ d) : False := by
  let T := common A κ x y
  have hT : T.Nodup := List.Nodup.sublist List.filter_sublist hn
  have hS : T ⊆ A := fun _ h => (in_common.mp h).1
  have hf : (A.length : Int) ≤ T.length + failures A κ x + failures A κ y := large A κ x y
  have hf' : 0 ≤ failures A κ x := by unfold failures loss row; omega
  obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp (show 0 < T.length by omega)
  have hZ := in_common.mp hz
  have he : ∀ w ∈ T, φ (R κ x w) = L ∧ φ (R κ y w) = 0 :=
    fun _ h => extremes hx hy ex ey hl ha hs h
  have h₁ := image_nodup T (R κ x) (by unfold R; intros; grind) hT
  have h₂ := image_nodup T (R κ y) (by unfold R; intros; grind) hT
  have h₃ : T.map (R κ x) ⊆ A := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact (in_common.mp hw).2.1
  have h₄ : T.map (R κ y) ⊆ A := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact (in_common.mp hw).2.2
  have hX : ∀ v ∈ T.map (R κ x), φ v = L := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact (he w hw).1
  have hY : ∀ v ∈ T.map (R κ y), φ v = 0 := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact (he w hw).2
  have hz₁ := (he z hz).1
  have hz₂ := (he z hz).2
  by_cases h0 : φ z = 0
  · have hm : (common A κ y y).Nodup := List.Nodup.sublist List.filter_sublist hn
    have hb := separate h₁ hm h₃ (fun _ h => (in_common.mp h).1) (by
      intro v hv hV
      have hv' := hX v hv
      have hh := in_common.mp hV
      have h := hs y hy v hh.1 hh.2.1 y hy z hZ.1 hZ.2.2
      have hv'' := ha _ hh.2.1
      unfold sum at h
      have hl' := Int.le_of_dvd (by omega) h
      omega)
    rw [List.length_map] at hb
    have hY' := successes A κ y
    omega
  by_cases hL : φ z = L
  · have hm : (common A κ x x).Nodup := List.Nodup.sublist List.filter_sublist hn
    have hb := separate h₂ hm h₄ (fun _ h => (in_common.mp h).1) (by
      intro v hv hV
      have hv' := hY v hv
      have hh := in_common.mp hV
      have h := hs x hx z hZ.1 hZ.2.1 x hx v hh.1 hh.2.1
      have hv'' := ha _ hh.2.1
      unfold sum at h
      have hl' := Int.le_of_dvd (by omega) h
      omega)
    rw [List.length_map] at hb
    have hX' := successes A κ x
    omega
  have hθ : ∀ v ∈ T, φ v = φ z := by
    intro v hv
    have hv' := (he v hv).1
    have hh := in_common.mp hv
    have a := ha z hZ.1
    have b := ha v hh.1
    rcases Int.lt_trichotomy (φ v) (φ z) with h | h | h
    · have t := hs x hx z hZ.1 hZ.2.1 x hx v hh.1 hh.2.1
      unfold sum at t
      have w := Int.le_of_dvd (by omega) t
      omega
    · exact h
    · have t := hs x hx v hh.1 hh.2.1 x hx z hZ.1 hZ.2.1
      unfold sum at t
      have w := Int.le_of_dvd (by omega) t
      omega
  have ht := noThree hT h₁ h₂ hS h₃ h₄ hθ hX hY hL h0 (by omega)
  rw [List.length_map, List.length_map] at ht
  omega

#print axioms OrchardSemicircle.extremes
#print axioms OrchardSemicircle.block
end OrchardSemicircle
