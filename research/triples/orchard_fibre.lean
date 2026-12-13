import triples.orchard_fibre_bound

/- Endpoint and interior counts for the large-cubic alternative at
   75 through 89. See fibres-80.md and fibres-75.md for their geometric derivation. -/
namespace OrchardFibre
open OrchardDeepCut (numbers belongs)
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

namespace Frame
variable (w : Frame)

def z (q : Int) : Int :=
  let t := w.c+q
  max w.d (min (w.H-t) (3*t-36*t*t*t/(w.r*w.r))-w.c)

def initial (s : Int) := max 1 (w.a-2*s)
def common (s q : Int) := w.m-2*(w.c+q)-2*s
def size (s q : Int) := max (w.initial s) (w.common s q)

def charge (s q : Int) :=
  s*w.parity (w.z q)+(w.m-s)*w.ep+w.initial s*(w.parity q-w.ep)

/-- A common label at 0. The opposite endpoint has size B and
    minimum excess u, while q is the larger of the two minima. -/
def endFail (s q A B : Int) :=
  let l := w.m-s-A-B
  A*(w.m-2*B)-l*l-s*s+B*(w.m-A-2*s)+s*(w.c+w.z q)

def endDegree (s q A B u : Int) :=
  let l := w.m-s-A-B
  let free := if 0 < s ∧ l=0 ∧ s ≤ B-w.c-u ∧
      9*(A*A+B*B+s*s-A*B-A*s-B*s) < w.r*w.r then 0 else s
  let missing := if w.n < 80 ∧ A < 2*B ∧ w.endFail s q A B+3*(B-1) > w.D
      then max 0 ((A-2*w.k)*(A-B)-A) else 0
  2*(s*max 0 (A-free-w.k)+l*max 0 (A-l-w.k))+B*w.parity u+missing

def endScan (s q : Int) : Bool :=
  let v := w.size s q
  (numbers (max v (w.m-w.c-q-2*s)) (w.m-s-v)).all (fun A =>
    (numbers v (w.m-s-A)).all (fun B =>
      decide (w.D < w.endFail s q A B) ||
      (numbers (max 0 (w.m-w.c-2*s-A)) q).all
        (fun u => decide (w.G < w.endDegree s q A B u))))

/-- A common label strictly inside the arc, of size T. -/
def interior (s q A B T : Int) :=
  let l := w.m-s-A-B-T
  let U := max 0 (A+T-s-w.k)
  let V := max 0 (A+B-s-l-w.k)
  let Q := min (A*B) (A*T)
  (A+B)*(w.m-w.c)-4*Q-l*l-2*s*B-s*s+
    s*w.parity (max (w.z q) U)+l*w.parity V+T*w.ep

def innerScan (s q : Int) : Bool :=
  let v := w.size s q
  let h := w.common s q
  (numbers v (w.m-s-v-h)).all (fun A =>
    (numbers A (w.m-s-A-h)).all (fun B =>
      (numbers h (w.m-s-A-B)).all (fun T =>
        decide (w.G < w.interior s q A B T))))

def reject (s q : Int) : Bool :=
  decide (w.G < w.charge s q) ||
    (decide (s < w.common s q) && w.endScan s q && w.innerScan s q)

def valid : Bool :=
  w.setup && (numbers 0 w.sMax).all (fun s =>
    (numbers 0 (w.d-1)).all (w.reject s))

def Endpoint (s q : Int) : Prop :=
  ∃ A B u : Int, w.size s q ≤ A ∧ w.size s q ≤ B ∧ A+B+s ≤ w.m ∧
    0 ≤ u ∧ u ≤ q ∧ w.m-w.c-u-2*s ≤ A ∧
    w.endFail s q A B ≤ w.D ∧ w.endDegree s q A B u ≤ w.G

def Interior (s q : Int) : Prop :=
  ∃ A B T : Int, w.size s q ≤ A ∧ A ≤ B ∧ w.common s q ≤ T ∧
    A+B+T+s ≤ w.m ∧ w.interior s q A B T ≤ w.G

/-- The geometric reduction supplies an arc with these inequalities
    once the preliminary bounds are true. -/
def Pattern : Prop :=
  w.Ready → ∃ s q : Int, 0 ≤ s ∧ s ≤ w.sMax ∧
    0 ≤ q ∧ q < w.d ∧ w.charge s q ≤ w.G ∧
    (s < w.common s q → w.Endpoint s q ∨ w.Interior s q)

theorem conflict (hv : w.valid = true) : ¬ w.Pattern := by
  obtain ⟨hs,ha⟩ := Bool.and_eq_true_iff.mp hv
  intro he
  obtain ⟨s,q,hs₀,hs₁,hq₀,hq₁,hc,hh⟩ := he (w.ready hs)
  have hj := List.all_eq_true.mp (List.all_eq_true.mp ha s (belongs hs₀ hs₁))
    q (belongs hq₀ (by omega))
  rcases Bool.or_eq_true_iff.mp hj with hbad|hok
  · have := of_decide_eq_true hbad
    omega
  obtain ⟨hpair,hi⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨hsize,hd⟩ := Bool.and_eq_true_iff.mp hpair
  rcases hh (of_decide_eq_true hsize) with he|he
  · obtain ⟨A,B,u,hA,hB,ht,hu,hq,hl,hf,hg⟩ := he
    have hx := List.all_eq_true.mp (List.all_eq_true.mp hd A
      (belongs (by omega) (by omega))) B (belongs hB (by omega))
    rcases Bool.or_eq_true_iff.mp hx with hy|hy
    · have := of_decide_eq_true hy
      omega
    have := of_decide_eq_true (List.all_eq_true.mp hy u (belongs (by omega) hq))
    omega
  obtain ⟨A,B,T,hA,hB,hT,ht,hg⟩ := he
  have := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hi A (belongs hA (by omega))) B
      (belongs hB (by omega))) T (belongs hT (by omega)))
  omega

end Frame

def Input (n : Int) : Prop :=
  ∃ m : Int, last n < m ∧ m ≤ top n ∧ (frame n m).Pattern

theorem checked : (numbers 80 89).all (fun n =>
    (numbers (last n+1) (top n)).all (fun m => (frame n m).valid)) = true := by
  decide +kernel

theorem certified {n m : Int} (hl : 80 ≤ n) (hu : n ≤ 89)
    (ha : last n < m) (hb : m ≤ top n) : (frame n m).valid = true :=
  List.all_eq_true.mp (List.all_eq_true.mp checked n (belongs hl hu))
    m (belongs (by omega) hb)

theorem exclude (n : Int) (hl : 80 ≤ n) (hu : n ≤ 89) : ¬ Input n := by
  rintro ⟨m,ha,hb,h⟩
  exact Frame.conflict _ (certified hl hu ha hb) h

/-- This branch is independent of the pricing of smaller curves. -/
def High (n m : Int) : Prop := start n ≤ m ∧ m ≤ top n ∧ (frame n m).Pattern

theorem early : (numbers 75 79).all (fun n =>
    (numbers (start n) (top n)).all (fun m => (frame n m).valid)) = true := by
  decide +kernel

theorem excludeHigh {n m : Int} (hl : 75 ≤ n) (hu : n ≤ 79) : ¬ High n m := by
  rintro ⟨ha,hb,h⟩
  exact Frame.conflict _ (List.all_eq_true.mp
    (List.all_eq_true.mp early n (belongs hl hu)) m (belongs ha hb)) h

end OrchardFibre
#print axioms OrchardFibre.early
#print axioms OrchardFibre.excludeHigh
#print axioms OrchardFibre.Frame.conflict
#print axioms OrchardFibre.checked
#print axioms OrchardFibre.certified
#print axioms OrchardFibre.exclude
