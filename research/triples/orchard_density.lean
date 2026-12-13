import triples.orchard_augment

/- An intermediate overlap restricts full and incomplete orbits
   differently. Isolate one large class and use a quadratic allowance
   on all others together. -/
namespace OrchardDensity
open OrchardNear (numbers belongs bonus E)
open OrchardAugment (W bound minimum cap omitted base margin eliminate Cover)
open OrchardSparse (lower)
open OrchardLosses (Small covers_small)
set_option maxHeartbeats 36000000
set_option maxRecDepth 18000

def ceiling (n m : Int) : Int := max (if n ≤ 245 then 21014 else 22052) ((2*(m-7)*(m-7)+2)/3)

/-- In the model with two complete orbits t counts paths on the repeated
    orbit, with multiple users counted twice. -/
theorem two_cycles (j r t u : Int) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hj : r+t ≤ j) (hcross : u ≤ 3*r*t) (hpairs : 2*u ≤ 3*t*t) :
    3*u ≤ 2*j*j := by
  have a := Int.mul_nonneg (show 0 ≤ j-r-t by omega) (show 0 ≤ j+r+t by omega)
  by_cases h : 2*r ≤ t
  · have b := Int.mul_nonneg (show 0 ≤ t-2*r by omega) (show 0 ≤ 2*t-r by omega)
    have eq : 2*j*j-3*u = 2*((j-r-t)*(j+r+t))+(t-2*r)*(2*t-r)+3*(3*r*t-u) := by grind
    omega
  have b := Int.mul_nonneg (show 0 ≤ 2*r-t by omega) (show 0 ≤ 2*r+5*t by omega)
  have eq : 2*(2*j*j-3*u) = 4*((j-r-t)*(j+r+t))+
      (2*r-t)*(2*r+5*t)+3*(3*t*t-2*u) := by grind
  omega

/-- Count failures in the two orbits and the outside rectangle at the
    repeated orbit. The last summand is permitted to be negative. -/
theorem populations (m p q s D : Int) (hn : m = p+q+s) (hs : 0 ≤ s)
    (hd : p*(p-s)+2*s*(q-s)+q*(q-p) ≤ D) (hcap : 4*D+1452 < m*m) :
    12 ≤ s := by
  have eq : 4*(p*(p-s)+2*s*(q-s)+q*(q-p)) =
      m*m+3*((q-p+s)*(q-p+s))-12*(s*s) := by subst m; grind
  have sq : 0 ≤ (q-p+s)*(q-p+s) := by
    rcases Int.le_total 0 (q-p+s) with h|h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  by_cases small : s ≤ 11
  · have a := Int.mul_nonneg (show 0 ≤ 11-s by omega) (show 0 ≤ 11+s by omega)
    have b : (11-s)*(11+s) = 121-s*s := by grind
    omega
  omega

theorem outside11 (m p q s D : Int) (hn : m = p+q+s) (hs : 0 ≤ s)
    (hd : p*(p-s)+2*s*(q-s)+q*(q-p) ≤ D) (hcap : 4*D+1200 < m*m) :
    11 ≤ s := by
  have eq : 4*(p*(p-s)+2*s*(q-s)+q*(q-p)) =
      m*m+3*((q-p+s)*(q-p+s))-12*(s*s) := by subst m; grind
  have sq : 0 ≤ (q-p+s)*(q-p+s) := by
    rcases Int.le_total 0 (q-p+s) with h|h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  by_cases small : s ≤ 10
  · have a := Int.mul_nonneg (show 0 ≤ 10-s by omega) (show 0 ≤ 10+s by omega)
    have b : (10-s)*(10+s) = 100-s*s := by grind
    omega
  omega

structure Piece (r : Int) (permits : Int → Int → Prop) (j u : Int) : Prop where
  size : u = 0 ∧ 0 ≤ j ∨ 3 ≤ j
  model : (2*u ≤ j*j+3 ∧ permits j u) ∨ (3*u ≤ 2*j*j ∧ u ≤ r*j)

theorem one {r j u : Int} {permits : Int → Int → Prop} (hr : 3 ≤ r) (h : Piece r permits j u) :
    0 ≤ j ∧ 3*u ≤ 2*j*j ∧ (u ≤ r*j ∨ (2*r ≤ j ∧ 2*u ≤ j*j+3 ∧ permits j u)) := by
  obtain ⟨hs,hb⟩ := h
  have hj : 0 ≤ j := by omega
  have hrj := Int.mul_nonneg (show 0 ≤ r by omega) hj
  have hh := Int.mul_nonneg (show 0 ≤ 2*j by omega) hj
  rcases hb with h|h
  · rcases hs with h₀|h₀
    · omega
    have ha := Int.mul_nonneg (show 0 ≤ j-3 by omega) (show 0 ≤ j+3 by omega)
    have he : (j-3)*(j+3) = j*j-9 := by grind
    have ht : 2*j*j = 2*(j*j) := by grind
    by_cases hl : j ≤ (2*r-1)
    · have hu := Int.mul_nonneg (show 0 ≤ j-1 by omega) (show 0 ≤ (2*r-1)-j by omega)
      have eq : (j-1)*((2*r-1)-j) = 2*(r*j)-(2*r-1)-j*j := by grind
      omega
    exact ⟨hj,by omega,Or.inr ⟨by omega,h⟩⟩
  · omega

theorem squares {a b u v : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 3*u ≤ 2*a*a) (hv : 3*v ≤ 2*b*b) : 3*(u+v) ≤ 2*(a+b)*(a+b) := by
  have := Int.mul_nonneg ha hb
  have eq : 2*(a+b)*(a+b) = 2*a*a+2*b*b+4*(a*b) := by grind
  omega

inductive Parts (r : Int) (permits : Int → Int → Prop) : Int → Int → Prop where
  | empty : Parts r permits 0 0
  | add {j u b M} : Piece r permits j u → Parts r permits b M → Parts r permits (j+b) (u+M)

theorem isolate {r b M : Int} {permits : Int → Int → Prop} (hr : 3 ≤ r) (h : Parts r permits b M) :
    0 ≤ b ∧ 3*M ≤ 2*b*b ∧
     (M ≤ r*b ∨ ∃ j u : Int, 2*r ≤ j ∧ j ≤ b ∧ 2*u ≤ j*j+3 ∧ permits j u ∧
        3*(M-u) ≤ 2*(b-j)*(b-j)) := by
  induction h with
  | empty => exact ⟨by decide,by decide,Or.inl (by simp)⟩
  | @add j u b M h _ ih =>
    obtain ⟨hj,hu,large⟩ := one hr h
    obtain ⟨hb,hm,rest⟩ := ih
    refine ⟨by omega,squares hj hb hu hm,?_⟩
    rw [Int.mul_add r j b]
    rcases large with cheap|⟨lo,mid,hi⟩
    · rcases rest with ok|⟨t,v,hl,ht,hv,hc,hh⟩
      · exact Or.inl (by omega)
      have := squares hj (show 0 ≤ b-t by omega) hu hh
      rw [show j+(b-t) = j+b-t by omega, show u+(M-v) = u+M-v by omega] at this
      exact Or.inr ⟨t,v,hl,by omega,hv,hc,this⟩
    · refine Or.inr ⟨j,u,lo,by omega,mid,hi,?_⟩
      rw [show j+b-j = b by omega, show u+M-u = M by omega]
      exact hm

abbrev Blocks (C : Int) := Parts 89 (fun _ u => u ≤ C)

theorem combine {C b M : Int} (h : Blocks C b M) (lower : 22052 ≤ C) (hsmall : b ≤ 280) :
    M ≤ 90*b ∨ M ≤ C+47*(b-210) := by
  obtain ⟨_,_,ok|⟨j,u,hl,hj,hs,hc,hv⟩⟩ := isolate (by decide) h
  · exact Or.inl (by omega)
  right
  by_cases big : 210 ≤ j
  · have ht := Int.mul_nonneg (show 0 ≤ 2*(b-j) by omega) (show 0 ≤ 70-(b-j) by omega)
    rw [Int.mul_sub,Int.mul_right_comm 2 (b-j) 70] at ht
    omega
  have ht := Int.mul_nonneg (show 0 ≤ 2*(210-j) by omega) (show 0 ≤ 102-(b-j) by omega)
  have hb := Int.mul_nonneg (show 0 ≤ 2*(b-j) by omega) (show 0 ≤ 280-b by omega)
  have eq : 2*(210-j)*(102-(b-j))+2*(b-j)*(280-b) =
      204*(210-j)+140*(b-j)-2*(b-j)*(b-j) := by grind
  have hh := Int.mul_nonneg (show 0 ≤ j-178 by omega) (show 0 ≤ 210-j by omega)
  have he : (j-178)*(210-j) = 210*210-388*(210-j)-j*j := by grind
  omega

theorem combine243 {C b M : Int} (h : Blocks C b M) (lower : 21014 ≤ C) (hsmall : b ≤ 271) :
    M ≤ 89*b ∨ M ≤ C+44*(b-205) := by
  obtain ⟨_,_,ok|⟨j,u,hl,hj,hs,hc,hv⟩⟩ := isolate (by decide) h
  · exact Or.inl (by omega)
  right
  by_cases big : 205 ≤ j
  · have ht := Int.mul_nonneg (show 0 ≤ 2*(b-j) by omega) (show 0 ≤ 66-(b-j) by omega)
    rw [Int.mul_sub,Int.mul_right_comm 2 (b-j) 66] at ht
    omega
  have ht := Int.mul_nonneg (show 0 ≤ 2*(205-j) by omega) (show 0 ≤ 102-(b-j) by omega)
  have hb := Int.mul_nonneg (show 0 ≤ 2*(b-j) by omega) (show 0 ≤ 271-b by omega)
  have eq : 2*(205-j)*(102-(b-j))+2*(b-j)*(271-b) =
      204*(205-j)+132*(b-j)-2*(b-j)*(b-j) := by grind
  have hh := Int.mul_nonneg (show 0 ≤ j-178 by omega) (show 0 ≤ 205-j by omega)
  have he : (j-178)*(205-j) = 205*205-383*(205-j)-j*j := by grind
  omega


/-- A large class using two incomplete runs has at most 120 entries
    on them. Subtract the missing pairs from the increasing chains. -/
theorem short_runs (j l u : Int) (hj : 172 ≤ j) (hl : 0 ≤ l) (hs : l ≤ 120)
    (h : 4*u ≤ 6*(l*l-max 0 (2*l-j)*max 0 (2*l-j)+3)) :
    u ≤ 98*j := by
  have cap := Int.mul_nonneg hl (show 0 ≤ 120-l by omega)
  rw [Int.mul_sub] at cap
  rw [Int.mul_comm l 120] at cap
  by_cases small : 2*l ≤ j
  · rw [show max 0 (2*l-j) = 0 by omega,Int.zero_mul] at h
    omega
  rw [show max 0 (2*l-j) = 2*l-j by omega] at h
  have a := Int.mul_nonneg (show 0 ≤ j by omega) (show 0 ≤ 120-l by omega)
  rw [Int.mul_sub,Int.mul_comm j 120] at a
  have b : 0 ≤ (7*l-4*j)*(7*l-4*j) := by
    rcases Int.le_total 0 (7*l-4*j) with t|t
    · exact Int.mul_nonneg t t
    · exact Int.mul_nonneg_of_nonpos_of_nonpos t t
  have eq : 16*(l*l-(2*l-j)*(2*l-j)) =
      8*(j*l)+l*l-(7*l-4*j)*(7*l-4*j) := by grind
  omega

def both (m : Int) := (2*(m-7)*(m-7)+2)/3
def other (m : Int) := (3*(m-20)*(m-20)+12)/4
def allowance (m : Int) := 15000+135*max 0 (m-181)
def limit (m j : Int) := min ((j*j+3)/2) (min (both m) (max (other m) (98*j)))

abbrev Window (m : Int) := Parts 86 (fun j u =>
    u ≤ both m ∧ (u ≤ other m ∨ u ≤ 98*j))

/-- The convex remainder on 0 ≤ z ≤ 272-j is bounded by its endpoints. -/
theorem window_checked : (numbers 179 188).all (fun m =>
    (numbers 172 272).all (fun j =>
      decide (3*limit m j-90*j+max 0 (2*(272-j)*(272-j)-90*(272-j)) ≤
        3*allowance m))) = true := by decide +kernel

theorem combine240 {m b M : Int} (h : Window m b M) (hl : 179 ≤ m)
    (hu : m ≤ 188) (hsmall : b ≤ 272) :
    M ≤ 86*b ∨ M ≤ allowance m+30*b := by
  obtain ⟨_,_,ok|⟨j,u,lo,hj,hs,⟨hc,hh⟩,hv⟩⟩ := isolate (by decide) h
  · exact Or.inl ok
  right
  have hw := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp window_checked m (belongs hl hu)) j (belongs (by omega) (by omega)))
  have cap : u ≤ limit m j := by unfold limit; omega
  by_cases low : b-j ≤ 45
  · have := Int.mul_nonneg (show 0 ≤ 2*(b-j) by omega) (show 0 ≤ 45-(b-j) by omega)
    rw [Int.mul_sub, Int.mul_right_comm 2 (b-j) 45] at this
    omega
  have high := Int.mul_nonneg (show 0 ≤ 272-b by omega)
    (show 0 ≤ 2*(272-j)+2*(b-j)-90 by omega)
  have eq : (272-b)*(2*(272-j)+2*(b-j)-90) =
      2*(272-j)*(272-j)-90*(272-j)-(2*(b-j)*(b-j)-90*(b-j)) := by grind
  omega

def money (n k : Int) : Int :=
  if n ≤ 242 then 5*(2*(733*(n-bonus n)-5380)-k*(n-k-k+1))-80*((n-k)*k)
  else if n ≤ 245 then 5*(2*(739*(n-bonus n)-5476)-k*(n-k-k+1))-80*((n-k)*k)
  else if n ≤ 248 then 5*(2*(741*(n-bonus n)-5484)-k*(n-k-k+1))-80*((n-k)*k)
  else OrchardSparse.money n k

def Account (n k x : Int) : Prop :=
  let m := n-k
  let U := k*(m-k+1)
  ∃ S g z J b v L M : Int, U+g ≤ S ∧ 0 ≤ g ∧ g+2*z ≤ E n ∧
    4*J ≤ (if n ≤ 242 then 366*(n-bonus n)-2688
           else if n ≤ 245 then 369*(n-bonus n)-2736
           else if n ≤ 248 then 370*(n-bonus n)-2740 else 377*(n-bonus n)-2768) ∧
    40*m*k+45*S+360*b+36*v ≤ 40*J+5*(g+z) ∧
    x*(m-x) ≤ m+S ∧ (x-2*k-2)*(m-x) ≤ g ∧
    0 ≤ v ∧ m*(m-1) ≤ L+S ∧ L ≤ M+8*b+3*v ∧
    (if n ≤ 242 then Window m b M else Blocks (ceiling n m) b M)

def M (n k : Int) :=
  (if n ≤ 242 then if k ≤ 54 then 131 else 129 else if n ≤ 245 then 130 else 133)-k
def pad (n k : Int) : Int := if n ≤ 242 ∧ k ≤ 54 then 5 else 6
def band (n k : Int) := 3+5*pad n k

def rangeOK (n k x : Int) : Bool :=
  let m := n-k
  if n ≤ 242 then
    decide (179 ≤ m ∧ m ≤ 188 ∧ 53 ≤ k ∧ k ≤ 62 ∧ 53 ≤ m-x ∧ m-x ≤ 75 ∧
      max (2*(m-x)) (m-(m-x+1)/2) ≤ 154 ∧ 4*cap n k+1200 < m*m ∧
      M n k ≤ 78 ∧ cap n k < (M n k+1)*(m-M n k-1))
  else
    decide (182 ≤ m ∧ m ≤ 195 ∧ 54 ≤ k ∧ k ≤ 64 ∧ 55 ≤ m-x ∧ m-x ≤ 78 ∧
      m-(m-x+1)/2 ≤ 159 ∧ 4*cap n k+1452 < m*m ∧
      cap n k < (M n k+1)*(m-M n k-1))

def costOK (n k x : Int) : Bool :=
  let m := n-k
  let T := lower m k x
  let P := money n k-85*T
  let L := m*(m-1)-T
  if n ≤ 242 then
    decide (179 ≤ m ∧ m ≤ 188 ∧ P < 273*720 ∧ 94*P < 720*L ∧
      38*P+720*allowance m < 720*L)
  else
    decide ((22052 ≤ ceiling n m ∧ P < 281*720 ∧ 98*P < 720*L ∧ 55*P+720*(ceiling n m-47*210) < 720*L) ∨
     (21014 ≤ ceiling n m ∧ P < 272*720 ∧ 97*P < 720*L ∧ 52*P+720*(ceiling n m-44*205) < 720*L))

def priced (n k x : Int) : Bool := rangeOK n k x && costOK n k x

theorem exclude (n k x : Int) (ht : priced n k x = true) : ¬ Account n k x := by
  rintro ⟨S,g,z,J,b,v,L,M,hS,hg,hz,hJ,hpay,hx,hx',hv,hL,hM,h⟩
  have he := (Bool.and_eq_true_iff.mp ht).2
  unfold costOK at he
  dsimp only at he
  unfold E at hz
  rw [Int.mul_assoc 40 (n-k)] at hpay
  have h₂ : 720*b+72*v ≤ money n k-85*S := by
    unfold money OrchardSparse.money
    repeat' first | omega | split | split at hJ
  have h₃ : lower (n-k) k x ≤ S := by unfold lower; omega
  unfold lower at h₃ he
  split at h
  · rw [ite_eq_left (by assumption)] at he
    obtain ⟨hl,hu,hb,ha,hq⟩ := of_decide_eq_true he
    have h₄ := combine240 h hl hu (by omega)
    omega
  rw [ite_eq_right (by assumption)] at he
  rcases of_decide_eq_true he with old|newRange
  · have h₄ := combine h old.1 (by omega)
    omega
  · have h₄ := combine243 h newRange.1 (by omega)
    omega

/-- The two Cauchy estimates, for completions in the retained set
    and in the holes, are given after clearing denominators. -/
structure Energy (u r M D : Int) : Prop where
  counts : ∃ B e : Int, 0 ≤ B ∧ B ≤ D ∧ u*r ≤ M*(u+r) ∧
    r*(u*u-B)*(u*u-B)+u*B*B ≤ u*r*e ∧ e ≤ u*u*u-u*r*(u-M)

theorem energy (u r M D : Int) (hu : 0 < u) (hr : 0 ≤ r) (hm : 0 < M)
    (h : Energy u r M D) : 9*r*(u-M) ≤ 6*D+4*u*M := by
  obtain ⟨B,e,hB,hd,havg,hlo,hhi⟩ := h.counts
  by_cases hz : r = 0
  · subst r
    have := Int.mul_pos hu hm
    rw [Int.mul_assoc 4]
    simp only [Int.mul_zero,Int.zero_mul]
    omega
  have hur := Int.mul_pos hu (show 0 < r by omega)
  have ha := Int.mul_le_mul_of_nonneg_left hhi (Int.le_of_lt hur)
  have hb := Int.mul_le_mul_of_nonneg_left (Int.le_trans hlo ha) (Int.le_of_lt hm)
  have hc := Int.mul_le_mul_of_nonneg_right havg (Int.mul_nonneg hB hB)
  have eq : u*r*(2*u*M*B-B*B-u*M*r*(u-M)) =
      M*(u*r*(u*u*u-u*r*(u-M)))-M*(r*(u*u-B)*(u*u-B)+u*B*B)+
        M*(u+r)*(B*B)-u*r*(B*B) := by grind
  have mid : 0 ≤ 2*u*M*B-B*B-u*M*r*(u-M) := by
    apply Int.nonneg_of_mul_nonneg_right _ hur
    omega
  have sq : 0 ≤ (3*B-2*u*M)*(3*B-2*u*M) := by
    rcases Int.le_total 0 (3*B-2*u*M) with a|a
    · exact Int.mul_nonneg a a
    · exact Int.mul_nonneg_of_nonpos_of_nonpos a a
  have eq' : u*M*(6*B+4*u*M-9*r*(u-M)) =
      9*(2*u*M*B-B*B-u*M*r*(u-M))+(3*B-2*u*M)*(3*B-2*u*M) := by grind
  have : 0 ≤ 6*B+4*u*M-9*r*(u-M) := by
    apply Int.nonneg_of_mul_nonneg_right _ (Int.mul_pos hu hm)
    omega
  omega

def rad (n k : Int) :=
  (6*cap n k+4*(n-k)*M n k)/(9*(n-k-pad n k-M n k))
def start (n k : Int) := base (n-k) k+6*min 0 (n-4*k-6)

def scan (n k : Int) : Bool :=
  let m := n-k
  let d := cap n k
  let g := omitted n k
  let v := rad n k
  decide (179 ≤ m ∧ 37 ≤ k ∧ k ≤ 64 ∧ d < (m-6)*(m-12) ∧
      0 ≤ g ∧ g < (pad n k+1)*(m-8-d/m-k-1) ∧ 0 < v ∧ 0 < start n k ∧
      0 < start n k+v*(2*m-3*k-band n k-2*v) ∧ 0 < M n k ∧ 2*M n k < m-8) &&
    (numbers (M n k+1) (m-9)).all
      (fun x => decide (d < x*(m-x) ∨ g < (x-2*k-2)*(m-x)) || priced n k x)

def test (n k : Int) : Bool :=
  let m := n-k
  decide (204 ≤ m ∧ 1 ≤ k ∧ 64*(k+4) ≤ 15*(m-4)) ||
    decide (bound n k < minimum n k) || scan n k

theorem checked : (numbers 240 251).all (fun n =>
    (numbers 4 (n-161)).all (test n)) = true := by decide +kernel

theorem classify (n k d g : Int) (hl : 240 ≤ n) (hu : n ≤ 251)
    (hk : 1 ≤ k) (hm : 161 ≤ n-k) (h : 4 ≤ k → Cover n k d g) :
    Small (n-k) k ∨ (scan n k = true ∧ d ≤ cap n k ∧ g ≤ omitted n k) := by
  by_cases small : k ≤ 3
  · exact Or.inl (covers_small n k (Or.inl ⟨by omega,small⟩) hk)
  obtain ⟨S,b,v,L,hlo,hg,he,hhi,hv,hJ,hL,hM,hD⟩ := (h (by omega)).count
  have hw : 450 ≤ W n (n-k) := by
    unfold W
    repeat' first | omega | split
  have hb : S ≤ bound n k := eliminate _ _ _ _ _ _ hw hv hJ hL hM
  have ht := List.all_eq_true.mp (List.all_eq_true.mp checked n (belongs hl hu))
    k (belongs (by omega) (by omega))
  unfold test at ht
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
  rcases ht with (yes|no)|good
  · exact Or.inl (by unfold Small; omega)
  · omega
  · unfold cap omitted
    exact Or.inr ⟨good,by omega,by omega⟩

theorem gap (n k x : Int) (ht : scan n k = true)
    (hd : x*(n-k-x) ≤ cap n k)
    (he : (x-2*k-2)*(n-k-x) ≤ omitted n k)
    (hs : rangeOK n k x = true → Account n k x) :
    x ≤ M n k ∨ n-k-8 ≤ x := by
  apply Classical.byContradiction
  intro hh
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).2 x
    (belongs (by omega) (by omega))
  rcases Bool.or_eq_true_iff.mp h with g|g
  · have := of_decide_eq_true g
    omega
  apply exclude _ _ _ g
  exact hs (Bool.and_eq_true_iff.mp g).1

theorem reinsertion (n k s r : Int) (ht : scan n k = true)
    (hs : 0 ≤ s) (hs' : s ≤ pad n k) (hr : 0 ≤ r)
    (h : Energy (n-k-s) r (M n k) (cap n k)) : 0 < margin (n-k-s) (k+s) r := by
  let m := n-k
  let v := rad n k
  obtain ⟨hm,hk,hk',_,_,_,hv,hb,hv',h₀,hsmall⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
  have hm' : m = n-k := rfl
  have hp : pad n k ≤ 6 := by unfold pad; split <;> omega
  have h₁ : r ≤ v := by
    apply (Int.le_ediv_iff_mul_le (show 0 < 9*(n-k-pad n k-M n k) by omega)).2
    have ha := energy _ _ _ _ (by omega) hr h₀ h
    have hc := Int.mul_nonneg (show 0 ≤ pad n k-s by omega) hr
    have hd := Int.mul_nonneg hs (show 0 ≤ M n k by omega)
    have he : r*(9*(n-k-pad n k-M n k)) = 9*r*(n-k-s-M n k)-9*((pad n k-s)*r) := by grind
    have hf : 4*(n-k-s)*M n k = 4*(n-k)*M n k-4*(s*M n k) := by grind
    omega
  have h₂ : 6*min 0 (n-4*k-6) ≤ s*(n-4*k+6-2*s) := by
    have ha := Int.mul_nonneg hs (show 0 ≤ n-4*k+6-2*s-min 0 (n-4*k-6) by omega)
    have hc := Int.mul_nonneg (show 0 ≤ 6-s by omega) (show 0 ≤ -min 0 (n-4*k-6) by omega)
    rw [Int.mul_sub] at ha
    rw [Int.mul_neg,Int.sub_mul] at hc
    omega
  have h₃ := Int.mul_nonneg hr (show 0 ≤ 5*pad n k-5*s by omega)
  have eq : margin (n-k-s) (k+s) r = base m k + r*(2*m-3*k-band n k-2*r) +
      s*(n-4*k+6-2*s)+r*(5*pad n k-5*s) := by unfold margin base m band; grind
  have hq : 0 < start n k + r*(2*m-3*k-band n k-2*r) := by
    by_cases hp : 0 ≤ 2*m-3*k-band n k-2*r
    · have := Int.mul_nonneg hr hp
      omega
    have h₄ := Int.mul_nonneg (show 0 ≤ v-r by omega)
      (show 0 ≤ 2*(v+r)-(2*m-3*k-band n k) by omega)
    change 0 < start n k+v*(2*m-3*k-band n k-2*v) at hv'
    have he : r*(2*m-3*k-band n k-2*r) = v*(2*m-3*k-band n k-2*v)+
        (v-r)*(2*(v+r)-(2*m-3*k-band n k)) := by grind
    omega
  unfold start at hq
  unfold m at *
  omega

end OrchardDensity
#print axioms OrchardDensity.two_cycles
#print axioms OrchardDensity.populations
#print axioms OrchardDensity.outside11
#print axioms OrchardDensity.short_runs
#print axioms OrchardDensity.combine240
#print axioms OrchardDensity.combine
#print axioms OrchardDensity.combine243
#print axioms OrchardDensity.exclude
#print axioms OrchardDensity.energy
#print axioms OrchardDensity.checked
#print axioms OrchardDensity.classify
#print axioms OrchardDensity.gap
#print axioms OrchardDensity.reinsertion
