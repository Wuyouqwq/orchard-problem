import triples.orchard_weights

/- The graph of internal pairs on exact triples with one exterior
   point. The following estimates only require a symmetric 0/1
   matrix. Diagonal zero is not needed for the moment inequality. -/
namespace OrchardPencil
open OrchardLosses
open OrchardIncidence (sum_sub sum_scale sum_nn swap)
set_option maxHeartbeats 5000000

variable {α : Type}

def matrix (P : List α) (a : α → α → Int) :=
  total P (fun i => total P (a i))

structure Graph (P : List α) (H : α → α → Int) (h : α → Int) (m B : Int) : Prop where
  size : (P.length : Int) = m
  count : total P h = B
  binary : ∀ i ∈ P, ∀ j ∈ P, H i j = 0 ∨ H i j = 1
  sym : ∀ i ∈ P, ∀ j ∈ P, H i j = H j i
  row : ∀ i ∈ P, total P (H i) = h i

variable {P : List α} {H : α → α → Int} {h : α → Int} {m B : Int}

theorem Graph.left (G : Graph P H h m B) (u : α → Int) :
    matrix P (fun i j => u i * H i j) = total P (fun i => u i*h i) := by
  unfold matrix
  apply total_eq
  intro i hi
  rw [sum_scale, G.row _ hi]

theorem Graph.right (G : Graph P H h m B) (u : α → Int) :
    matrix P (fun i j => u j * H i j) = total P (fun i => u i*h i) := by
  rw [← G.left u]
  unfold matrix
  rw [swap P P (fun i j => u j * H i j)]
  apply total_eq
  intro i hi
  apply total_eq
  intro j hj
  rw [← G.sym i hi j hj]

theorem self_nn (z : Int) : 0 ≤ z*z := by
  by_cases a : 0 ≤ z
  · exact Int.mul_nonneg a a
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

def energy (P : List α) (h : α → Int) := total P (fun i => h i*h i)

theorem Graph.variance_row (G : Graph P H h m B) (i : α) (hi : i ∈ P) :
    0 ≤ (m*m*m*m+2*m*m*B)*h i - (m*m*m)*(h i*h i) -
      (2*m*m*m)*total P (fun j => h j*H i j) + (m*m*energy P h-m*B*B) := by
  have hp : 0 ≤ total P (fun j =>
      (m*m*m*m+2*m*m*B-2*m*m*m*h i)*H i j - (2*m*m*m)*(h j*H i j)
      + (m*h i-B)*(m*h i-B) + (m*m)*(h j*h j) + (2*m*(m*h i-B))*h j) := by
    apply sum_nn
    intro j hj
    have h₀ := self_nn (m*m*H i j-m*h i-m*h j+B)
    rcases G.binary i hi j hj with hz|hz <;> rw [hz] at h₀ ⊢ <;> grind
  rw [total_add, total_add, total_add, sum_sub, sum_scale, sum_scale, total_const,
    sum_scale, sum_scale, G.row i hi, G.count, G.size] at hp
  unfold energy
  grind

/-- Square the error after subtracting row and column means.
    The denominator m² is cleared before summation. -/
theorem Graph.variance (G : Graph P H h m B) (hm : 0 < m) :
    2*m*energy P h ≤ m*m*B+B*B := by
  have hp := sum_nn P (f := fun i =>
    (m*m*m*m+2*m*m*B)*h i - (m*m*m)*(h i*h i) -
      (2*m*m*m)*total P (fun j => h j*H i j) + (m*m*energy P h-m*B*B))
    (G.variance_row)
  rw [total_add, sum_sub, sum_sub, sum_scale, sum_scale, sum_scale,
    total_const, G.size, G.count] at hp
  have ht : total P (fun i => total P (fun j => h j*H i j)) = energy P h := G.right h
  rw [ht] at hp
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hm hm)
  unfold energy at *
  grind

/-- Sum an affine expression in the two endpoint weights over the
    ordered edges. -/
theorem Graph.affine (G : Graph P H h m B) (a : Int) (u : α → Int) :
    matrix P (fun i j => (a-u i-u j) * H i j) =
      a*B-2*total P (fun i => u i*h i) := by
  have ha : matrix P (fun i j => a * H i j) = a*B := by
    rw [G.left (fun _ => a), sum_scale, G.count]
  have hb := G.left u
  have hc := G.right u
  unfold matrix at *
  have hs : (fun i => total P (fun j => (a-u i-u j)*H i j)) =
      fun i => total P (fun j => a*H i j) -
        total P (fun j => u i*H i j) - total P (fun j => u j*H i j) := by
    funext i
    rw [← sum_sub, ← sum_sub]
    apply total_eq
    intros
    grind
  rw [hs, sum_sub, sum_sub, ha, hb, hc]
  omega

def mass (P : List α) (H : α → α → Int) (s : α → Int) :=
  matrix P (fun i j => (s i*s j)*H i j)

/-- At each pivot split the m-1 other points into pure-triple
    partners, mixed-triple partners and defective partners. -/
structure Rows (P : List α) (h g s : α → Int) (m k : Int) : Prop where
  part : ∀ i ∈ P, 0 ≤ h i ∧ h i ≤ k ∧ 0 ≤ g i ∧ 0 ≤ s i ∧
    h i+g i+s i=m-1

variable {g s : α → Int} {k : Int}

theorem unit {m k a b u v p q x : Int}
    (ha : 0 ≤ a ∧ a ≤ k ∧ 0 ≤ u ∧ 0 ≤ p ∧ a+u+p=m-1)
    (hb : 0 ≤ b ∧ b ≤ k ∧ 0 ≤ v ∧ 0 ≤ q ∧ b+v+q=m-1)
    (hy : x ≤ m-1-k) :
    (m-1-k)*(m-1-k)+2*k*x - (x*a+(m-1)*u) - (x*b+(m-1)*v) ≤ p*q := by
  have h₀ := Int.mul_nonneg (show 0 ≤ k-a by omega) (show 0 ≤ k-b by omega)
  have h₁ := Int.mul_nonneg (show 0 ≤ m-1-k-x by omega) (show 0 ≤ 2*k-a-b by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ v by omega)
  have h₃ := Int.mul_nonneg (show 0 ≤ b+v by omega) (show 0 ≤ u by omega)
  rw [show p = m-1-a-u by omega, show q = m-1-b-v by omega]
  grind

theorem estimate (G : Graph P H h m B) (R : Rows P h g s m k)
    (hm : k < m) (hk : 0 ≤ k) (x : Int) (hy : x ≤ m-1-k) :
    ((m-1-k)*(m-1-k)+2*k*x)*B - 2*x*energy P h ≤
      mass P H s + 2*(m-1)*k*total P g := by
  let a := (m-1-k)*(m-1-k)+2*k*x
  let u := fun i => x*h i+(m-1)*g i
  have hp : matrix P (fun i j => (a-u i-u j)*H i j) ≤ mass P H s := by
    apply total_le
    intro i hi
    apply total_le
    intro j hj
    exact Int.mul_le_mul_of_nonneg_right
      (unit (R.part i hi) (R.part j hj) hy)
      (by rcases G.binary i hi j hj with hz|hz <;> omega)
  rw [G.affine] at hp
  have he : total P (fun i => u i*h i) ≤
      x*energy P h + ((m-1)*k)*total P g := by
    unfold energy
    rw [← sum_scale, ← sum_scale, ← total_add]
    apply total_le
    intro i hi
    have ha := R.part i hi
    have hz := Int.mul_nonneg (show 0 ≤ (m-1)*g i from
      Int.mul_nonneg (by omega) ha.2.2.1) (show 0 ≤ k-h i by omega)
    unfold u
    grind
  unfold a at hp
  grind

/-- The second estimate still charges the weighted pairs if only a
    few vertices have the largest possible number of mixed partners. -/
theorem two_bounds (G : Graph P H h m B) (R : Rows P h g s m k)
    (hm : k < m) (hk : 0 ≤ k) (d : Int) (hd : d=m-1-k) (w : Int)
    (hw : mass P H s + 2*(m-1)*k*total P g ≤ w) :
    d*d*B ≤ w ∧ d*B*(m*(k-1)-B) ≤ m*w := by
  have h₁ := estimate G R hm hk 0 (by omega)
  have h₂ := estimate G R hm hk d (by omega)
  have h₃ := G.variance (by omega)
  have hp := Int.mul_le_mul_of_nonneg_left (Int.le_trans h₂ hw) (show 0 ≤ m by omega)
  have hq := Int.mul_le_mul_of_nonneg_left h₃ (show 0 ≤ d by omega)
  subst d
  constructor <;> grind

/-- A closed expression independent of the actual mixed count B. -/
theorem coarse {m k d w : Int} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hd : d=m-1-k) (hd' : 0 ≤ d) (hb : (k-1)*d ≤ B)
    (h₁ : d*d*B ≤ w) (h₂ : d*B*(m*(k-1)-B) ≤ m*w) :
    3*(k-1)*(m-2)*d*d ≤ 8*w := by
  have hs := Int.mul_nonneg hd' hd'
  by_cases small : 3*(k-1)*(m-2) ≤ 8*B
  · have hp := Int.mul_le_mul_of_nonneg_right small hs
    grind
  have ht : 8*d < 3*(m-2) := by
    by_cases h : 8*d < 3*(m-2)
    · exact h
    have hx := Int.mul_le_mul_of_nonneg_left (show 3*(m-2) ≤ 8*d by omega)
      (show 0 ≤ k-1 by omega)
    exfalso
    grind
  have hz : 3*m*(m-2) ≤ 8*(m*(k-1)-B) := by
    have hx := Int.mul_le_mul_of_nonneg_left (show 3*(m-2) ≤ 5*(k-1) by omega)
      (show 0 ≤ m by omega)
    grind
  have ha := Int.mul_le_mul_of_nonneg_left hb hd'
  have hc := Int.mul_le_mul_of_nonneg_right ha
    (show 0 ≤ 3*m*(m-2) from Int.mul_nonneg (by omega) (by omega))
  have he := Int.mul_le_mul_of_nonneg_left hz (show 0 ≤ d*B from
    Int.mul_nonneg hd' (Int.le_trans (Int.mul_nonneg (by omega) hd') hb))
  apply Int.le_of_mul_le_mul_left _ (show 0 < m by omega)
  grind

end OrchardPencil
#print axioms OrchardPencil.Graph.variance
#print axioms OrchardPencil.two_bounds
#print axioms OrchardPencil.coarse
