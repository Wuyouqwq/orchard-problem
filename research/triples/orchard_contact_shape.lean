import triples.orchard_contact_charge

namespace OrchardCompare
set_option maxHeartbeats 12000000

/-- An empty table gives zero, so the certificate generator must
    supply at least one line for every class key. -/
def limit (i : Int) : List (Int × Int) → Int
  | [] => 0
  | [(p,x)] => p*i+x
  | (p,x)::rest => min (p*i+x) (limit i rest)

def small (r : Row) : Int := if r.kind=1 then 41 else 0
def rest (r : Row) : Int := if r.kind=2 then 51 else 38
def raw (r : Row) (i : Int) (tbl : List (Int × Int)) :=
  if r.kind ≤ 1 then max (small r*i) (min ((i*i+3)/2) (limit i tbl)) else limit i tbl

def pairSum (c i v : Int) := 2*v ≤ i*i+3 ∨ v ≤ c*i

/-- The two statistics share the same number of positions. -/
inductive Parts (r : Row) : Int → Int → Int → Prop where
  | nil : Parts r 0 0 0
  | add {i w u j v t} : 3 ≤ i → pairSum (small r) i w → pairSum (small r) i u →
      w ≤ raw r i r.old → u ≤ raw r i r.whole →
      Parts r j v t → Parts r (i+j) (w+v) (u+t)

/-- Paths in unused classes can be removed, with all counts unchanged.
    For an active primary term they reduce the excess, so the smaller
    path count suffices for the exclusion. -/
def Model (r : Row) (j w u : Int) :=
  (r.kind ≤ 1 ∧ Parts r j w u) ∨
  (1 < r.kind ∧ ∃ i t : Int, 0 ≤ i ∧ 0 ≤ t ∧ j=i+t ∧
    2*(w-raw r i r.old) ≤ t*t+3 ∧ 2*(u-raw r i r.whole) ≤ t*t+3 ∧
    w-raw r i r.old ≤ rest r*t ∧ u-raw r i r.whole ≤ rest r*t)

variable {r : Row} {j w u : Int}

def joinOK (c i v : Int) := (i=0 ∧ v=0) ∨ (3 ≤ i ∧ pairSum c i v)

theorem addOK {c i v t z : Int} (hi : joinOK c i v) (ht : joinOK c t z) :
    joinOK c (i+t) (v+z) := by
  rcases hi with ⟨rfl,rfl⟩ | ⟨hi,ha⟩
  · simpa using ht
  rcases ht with ⟨rfl,rfl⟩ | ⟨ht,hb⟩
  · simpa using (show joinOK c i v from Or.inr ⟨hi,ha⟩)
  right
  refine ⟨by omega,?_⟩
  unfold pairSum at *
  have e : (i+t)*(i+t) = i*i+t*t+2*(i*t) := by grind
  have h := Int.mul_le_mul_of_nonneg_left ht (show 0 ≤ i by omega)
  rw [Int.mul_comm i 3] at h
  rw [Int.mul_add c]
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · omega
  · by_cases hh : c ≤ i
    · have := Int.mul_le_mul_of_nonneg_right hh (show 0 ≤ t by omega)
      have := Int.mul_le_mul_of_nonneg_left ht (show 0 ≤ t by omega)
      omega
    have := Int.mul_le_mul_of_nonneg_right (show i ≤ c by omega) (show 0 ≤ i by omega)
    have := Int.mul_le_mul_of_nonneg_right hi (show 0 ≤ i by omega)
    omega
  · by_cases hh : c ≤ t
    · have := Int.mul_le_mul_of_nonneg_right hh (show 0 ≤ i by omega)
      rw [Int.mul_comm t i] at this
      have := Int.mul_le_mul_of_nonneg_right hi (show 0 ≤ i by omega)
      omega
    have := Int.mul_le_mul_of_nonneg_right (show t ≤ c by omega) (show 0 ≤ t by omega)
    have := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ t by omega)
    omega
  omega

theorem total (h : Parts r j w u) :
    0 ≤ j ∧ joinOK (small r) j w ∧ joinOK (small r) j u := by
  induction h with
  | nil => exact ⟨by omega,Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  | add hi hw hu _ _ _ ih =>
    exact ⟨by omega,addOK (.inr ⟨hi,hw⟩) ih.2.1,addOK (.inr ⟨hi,hu⟩) ih.2.2⟩

def height (c j : Int) := max (j+2) (4*c)

theorem low_part {c i J v : Int} (hi : 3 ≤ i) (h : pairSum c i v) (hl : 2*i ≤ J) :
    4*v ≤ height c J*i := by
  have h₀ := Int.mul_le_mul_of_nonneg_right
    (show 2*i+2 ≤ height c J by unfold height; omega) (show 0 ≤ i by omega)
  have h₁ := Int.mul_le_mul_of_nonneg_right
    (show 4*c ≤ height c J by unfold height; omega) (show 0 ≤ i by omega)
  rw [Int.add_mul,Int.mul_assoc 2] at h₀
  rw [Int.mul_assoc 4] at h₁
  unfold pairSum at h
  omega

theorem decompose {J : Int} (h : Parts r j w u) :
    (4*w ≤ height (small r) J*j ∧ 4*u ≤ height (small r) J*j) ∨
    ∃ i t x y v z : Int, J ≤ 2*i ∧ 0 ≤ i ∧ 0 ≤ t ∧ j=i+t ∧ w=x+v ∧ u=y+z ∧
      x ≤ raw r i r.old ∧ y ≤ raw r i r.whole ∧
      joinOK (small r) t v ∧ joinOK (small r) t z := by
  induction h with
  | nil => left; simp
  | @add i x y j v z hi hx hy hp hq h ih =>
    by_cases dom : J ≤ 2*i
    · obtain ⟨ht,hv,hz⟩ := total h
      exact Or.inr ⟨i,j,x,y,v,z,dom,by omega,ht,rfl,rfl,rfl,hp,hq,hv,hz⟩
    rcases ih with weak|⟨a,b,c,d,e,f,ha,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
    · left
      have ha := low_part hi hx (show 2*i ≤ J by omega)
      have hb := low_part hi hy (show 2*i ≤ J by omega)
      rw [Int.mul_add (height _ _)]
      omega
    exact Or.inr ⟨a,i+b,c,d,x+e,y+f,ha,h₀,by omega,by omega,by omega,by omega,h₅,h₆,
      addOK (.inr ⟨hi,hx⟩) h₇,addOK (.inr ⟨hi,hy⟩) h₈⟩

def residual (r : Row) (t : Int) :=
  if r.kind ≤ 1 then max (t*t+3) (2*small r*t)
  else if t ≤ 2*rest r then t*t+3 else 2*rest r*t

def Split (r : Row) (j w u : Int) :=
  (r.kind ≤ 1 ∧ 4*w ≤ height (small r) j*j ∧ 4*u ≤ height (small r) j*j) ∨
  ∃ i t : Int, 0 ≤ i ∧ 0 ≤ t ∧ j=i+t ∧ (r.kind ≤ 1 → t ≤ i) ∧
    2*w ≤ 2*raw r i r.old+residual r t ∧ 2*u ≤ 2*raw r i r.whole+residual r t

theorem residual_low {i t x v : Int} {tbl : List (Int × Int)}
    (h : r.kind ≤ 1) (hx : x ≤ raw r i tbl) (hv : joinOK (small r) t v) :
    2*(x+v) ≤ 2*raw r i tbl+residual r t := by
  unfold residual
  rw [ite_eq_left h,Int.mul_assoc 2]
  rcases hv with ⟨rfl,rfl⟩|⟨_,hq⟩
  · simp; omega
  unfold pairSum at hq
  omega

theorem shape (h : Model r j w u) : Split r j w u := by
  rcases h with ⟨hl,hs⟩|⟨hl,i,t,hi,ht,hj,h₁,h₂,h₃,h₄⟩
  · rcases decompose (J:=j) hs with flat|⟨i,t,x,y,v,z,h₀,hi,ht,hj,rfl,rfl,hx,hy,hv,hz⟩
    · exact Or.inl ⟨hl,flat⟩
    exact Or.inr ⟨i,t,hi,ht,hj,by omega,residual_low hl hx hv,residual_low hl hy hz⟩
  right
  refine ⟨i,t,hi,ht,hj,by omega,?_⟩
  unfold residual
  rw [ite_eq_right (by omega),Int.mul_assoc 2]
  split <;> omega

end OrchardCompare
#print axioms OrchardCompare.addOK
#print axioms OrchardCompare.decompose
#print axioms OrchardCompare.shape
