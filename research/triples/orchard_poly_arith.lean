import triples.orchard_polyline

/- Univariate degree calculus for polynomial functions on an infinite field. -/
namespace OrchardPlane
open Lean.Grind
set_option maxHeartbeats 3000000

variable {K : Type} [Field K] {m n : Nat} {f g : K → K}

/-- There are arbitrarily many distinct elements outside any singleton. -/
def Many (K : Type) : Prop :=
  ∀ (a : K) (n : Nat), ∃ xs : List K, xs.Nodup ∧ a ∉ xs ∧ n < xs.length

def Poly (f : K → K) : Prop := ∃ n, Deg n f

theorem Deg.poly (h : Deg n f) : Poly f := ⟨n,h⟩

theorem Poly.add (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  exact ⟨n+m,(hn.weaken (by omega)).add (hm.weaken (by omega))⟩

theorem Poly.sub (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  exact ⟨n+m,(hn.weaken (by omega)).sub (hm.weaken (by omega))⟩

theorem Poly.mul (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  exact ⟨n+m,hn.mul hm⟩

theorem Deg.pow (n : Nat) : Deg n (fun x : K => x^n) := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; exact Deg.const _ _
  | succ n ih =>
    simp only [Semiring.pow_succ]
    exact ih.mul Deg.coord

def Below : Nat → (K → K) → Prop
  | 0, f => ∀ x, f x = 0
  | n+1, f => Deg n f

def Exact (n : Nat) (f : K → K) : Prop := Deg n f ∧ ¬ Below n f

theorem Below.zero (n : Nat) : Below n (fun _ : K => 0) := by
  cases n with
  | zero => intro; rfl
  | succ n => exact Deg.const n _

theorem Below.deg (h : Below n f) : Deg n f := by
  cases n with
  | zero => intro x y; rw [h x, h y]
  | succ n => exact Deg.up h

theorem Below.add (hf : Below n f) (hg : Below n g) :
    Below n (fun x => f x + g x) := by
  cases n with
  | zero => intro x; have := hf x; have := hg x; grind
  | succ n => exact Deg.add hf hg

theorem Below.sub (hf : Below n f) (hg : Below n g) :
    Below n (fun x => f x - g x) := by
  cases n with
  | zero => intro x; have := hf x; have := hg x; grind
  | succ n => exact Deg.sub hf hg

theorem Below.scale (hf : Below n f) (a : K) :
    Below n (fun x => a * f x) := by
  cases n with
  | zero => intro x; have := hf x; grind
  | succ n => exact Deg.scale hf _

theorem Below.mul (hf : Below n f) (hg : Deg m g) :
    Below (n+m) (fun x => f x * g x) := by
  cases n with
  | zero =>
    rw [show (fun x => f x * g x) = (fun _ => 0) by funext x; have := hf x; grind]
    exact Below.zero _
  | succ n =>
    rw [Nat.succ_add]
    exact Deg.mul hf hg

theorem Deg.lead (h : Deg n f) : ∃ c : K, Below n (fun x => f x - c*x^n) := by
  induction n generalizing f with
  | zero =>
    refine ⟨f 0, ?_⟩
    intro x
    have := h x 0
    simp only [Semiring.pow_zero]
    grind
  | succ n ih =>
    obtain ⟨d,hd,he⟩ := h 0
    obtain ⟨c,hc⟩ := ih hd
    refine ⟨c,?_⟩
    have hh : Deg n (fun x => (d x-c*x^n)*x) := hc.mul Deg.coord
    rw [show (fun x => f x-c*x^(n+1)) =
       (fun x => (d x-c*x^n)*x+f 0) by
         funext x
         have := he x
         rw [Semiring.pow_succ]
         grind]
    exact hh.add (Deg.const _ _)

theorem Exact.lead (h : Exact n f) :
    ∃ c : K, c ≠ 0 ∧ Below n (fun x => f x - c*x^n) := by
  obtain ⟨c,hc⟩ := h.1.lead
  refine ⟨c, ?_, hc⟩
  intro hz
  rw [show (fun x => f x - c*x^n) = f by funext x; grind] at hc
  exact h.2 hc

theorem unique_off (big : Many K) (hf : Poly f) (a : K)
    (hz : ∀ x, x ≠ a → f x = 0) : ∀ x, f x = 0 := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨xs,nd,ha,hl⟩ := big a n
  exact hn.many xs nd (fun x hx => hz x (by intro e; subst x; exact ha hx)) hl

theorem pow_exact (big : Many K) (n : Nat) (c : K) (hc : c ≠ 0) :
    ¬ Below n (fun x : K => c*x^n) := by
  induction n with
  | zero =>
    intro h
    have h₀ := h 0
    simp only [Semiring.pow_zero] at h₀
    grind
  | succ n ih =>
    intro h
    have h₀ : Deg n (fun x : K => c*x^(n+1)) := h
    cases n with
    | zero =>
      have := h₀ 1 0
      simp only [Semiring.pow_succ, Semiring.pow_zero] at this
      grind
    | succ n =>
      obtain ⟨u,hu,he⟩ := h₀ 0
      have eq : ∀ x, u x - c*x^(n+1) = 0 := by
        apply unique_off big (hu.poly.sub (((Deg.pow _).scale c).poly)) 0
        intro x hx
        have ht := he x
        dsimp only at ht
        rw [Semiring.pow_succ x (n+1), Semiring.pow_succ (0:K) (n+1)] at ht
        grind
      have eq' : (fun x : K => c*x^(n+1)) = u := by funext x; have := eq x; grind
      apply ih
      rw [eq']
      exact hu

theorem Exact.mul (big : Many K) (hf : Exact n f) (hg : Exact m g) :
    Exact (n+m) (fun x => f x * g x) := by
  obtain ⟨a,ha,hf'⟩ := hf.lead
  obtain ⟨b,hb,hg'⟩ := hg.lead
  have hr := hf'.mul hg.1
  have hs := hg'.mul ((Deg.pow n).scale a)
  rw [Nat.add_comm m n] at hs
  refine ⟨hf.1.mul hg.1, ?_⟩
  intro h
  apply pow_exact big (n+m) (a*b) (by grind)
  have hq := (h.sub hr).sub hs
  rw [show (fun x : K => f x*g x - (f x - a*x^n)*g x - (g x - b*x^m)*(a*x^n)) =
      (fun x => a*b*x^(n+m)) by
        funext x
        rw [Semiring.pow_add]
        grind] at hq
  exact hq

theorem exact_or_zero (hf : Poly f) :
    (∀ x, f x = 0) ∨ ∃ n, Exact n f := by
  obtain ⟨n,h⟩ := hf
  induction n with
  | zero =>
    by_cases t : Below 0 f
    · exact Or.inl t
    · exact Or.inr ⟨0,h,t⟩
  | succ n ih =>
    by_cases t : Below (n+1) f
    · exact ih t
    · exact Or.inr ⟨n+1,h,t⟩

theorem Poly.cancel (big : Many K) (hf : Poly f) (hg : Poly g)
    (hn : ∃ x, f x ≠ 0) (h : ∀ x, f x * g x = 0) : ∀ x, g x = 0 := by
  obtain ⟨x,hx⟩ := hn
  rcases exact_or_zero hf with z | ⟨n,h₁⟩
  · exact (hx (z x)).elim
  rcases exact_or_zero hg with t | ⟨m,h₂⟩
  · exact t
  have hem := Exact.mul big h₁ h₂
  rw [funext h] at hem
  exact (hem.2 (Below.zero _)).elim

theorem reduce_top (hf : Deg n f) (hg : Exact m g) (hle : m ≤ n) :
    ∃ q, Poly q ∧ Below n (fun x => f x - q x * g x) := by
  obtain ⟨a,ha⟩ := hf.lead
  obtain ⟨b,hb,hb'⟩ := hg.lead
  have hq := (Deg.pow (n-m)).scale (a/b)
  refine ⟨_,hq.poly,?_⟩
  have hr := hb'.mul hq
  rw [Nat.add_sub_of_le hle] at hr
  have eq : (fun x => f x - a*x^n - (g x - b*x^m) * (a/b*x^(n-m))) =
      (fun x => f x - (a/b*x^(n-m))*g x) := by
    funext x
    have hh : x^n = x^m * x^(n-m) := by
      rw [← Semiring.pow_add, Nat.add_sub_of_le hle]
    rw [hh]
    have h₁ := Field.div_mul_cancel (x := a) hb
    grind
  rw [← eq]
  exact ha.sub hr

/-- Division with a degree bound on the remainder, as an equality
    of functions. No coefficient vectors enter the interface. -/
theorem divide_deg (hf : Deg n f) (hg : Exact m g) :
    ∃ q, Poly q ∧ Below m (fun x => f x - q x * g x) := by
  induction n generalizing f with
  | zero =>
    by_cases h : m = 0
    · subst m
      exact reduce_top hf hg (by omega)
    · refine ⟨_,(Deg.const 0 0).poly,?_⟩
      rw [show (fun x => f x - 0 * g x) = f by funext; grind]
      cases m with
      | zero => contradiction
      | succ m => exact hf.weaken (m:=m) (by omega)
  | succ n ih =>
    by_cases h : m ≤ n+1
    · obtain ⟨q,hq,hr⟩ := reduce_top hf hg h
      obtain ⟨t,ht,hu⟩ := ih hr
      refine ⟨_,hq.add ht,?_⟩
      rw [show (fun x => f x - q x * g x - t x * g x) =
          (fun x => f x - (q x + t x) * g x) by funext; grind] at hu
      exact hu
    · refine ⟨_,(Deg.const 0 0).poly,?_⟩
      rw [show (fun x => f x - 0 * g x) = f by funext; grind]
      cases m with
      | zero => omega
      | succ m => exact hf.weaken (m:=m) (by omega)

theorem divide (hf : Poly f) (hg : Exact m g) :
    ∃ q, Poly q ∧ Below m (fun x => f x - q x * g x) := by
  obtain ⟨_,hc⟩ := hf
  exact divide_deg hc hg

#print axioms Exact.mul
#print axioms Poly.cancel
#print axioms divide

end OrchardPlane
