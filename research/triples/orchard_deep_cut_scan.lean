import triples.orchard_deep_cut_data

/- Integer endpoint and translation certificates for the large-cubic
   loss. The range check unfolds the same table used by target. -/
namespace OrchardDeepCut
set_option maxRecDepth 20000
set_option maxHeartbeats 180000000

def numbers (lo hi : Int) : List Int :=
  (List.range (hi-lo+1).toNat).map (fun (j : Nat) => lo+(j : Int))

theorem belongs {lo hi i : Int} (hl : lo ≤ i) (hh : i ≤ hi) :
    i ∈ numbers lo hi := by
  unfold numbers
  exact List.mem_map.mpr ⟨(i-lo).toNat,List.mem_range.mpr (by omega),by omega⟩

def f (n : Int) : Int := n - 4 - (if n%3=0 then 2 else 0)
def failures (n m k w : Int) : Int := m+k*(m-k+1)-f n+w-3
def defects (n w : Int) : Int := min (2*f n) (2*((w-3)/3))
def base (u l : Int) : Int := u*l-l*l-9*u-3*l+13
def margin (u l r : Int) : Int := base u l+r*(2*u-2*r-3*l-3)
def radius (u l M : Int) : Int :=
  max 0 ((4*u*M-3*base u l)/(9*(u-M-l-1)))

def endpoint (u l M : Int) : Bool :=
  decide (0 < u ∧ 0 < u-M-l-1 ∧ 0 < base u l ∧ 0 < margin u l (radius u l M))

def certify (n m k : Int) (t : Row) : Bool :=
  let D := failures n m k t.w
  let G := defects n t.w
  let e := t.H-D/m-k-1
  decide (t.w = 0) ||
    (decide (0 < t.w ∧ t.w%3=0 ∧ 0 < t.M ∧ 2*t.M < t.H ∧ t.H ≤ m ∧
      0 ≤ G ∧ G < 6*e ∧ D < (m-5)*(m-10) ∧ G < 4*(m-k-4) ∧
      (t.s=1 ∨ (t.s=0 ∧ G < e))) &&
     (numbers 0 t.s).all (fun i => endpoint (m-i) (k+i) t.M) &&
     (numbers (t.M+1) (t.H-1)).all (fun x =>
       decide (D < x*(m-x) ∨ G < (x-2*k-2)*(m-x))))

def good (n m : Int) := certify n m (n-m) (row n m)

theorem checked : (numbers 120 150).all (fun n =>
    (numbers ((3*n+3)/4) ((4*n+13)/5)).all (good n)) = true := by
  decide +kernel

theorem certified {n m k : Int} (hl : 120 ≤ n) (hh : n ≤ 150)
    (hs : n = m+k) (h₁ : 3*k ≤ m) (h₂ : m < 4*k+14) :
    certify n m k (row n m) = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked n (belongs hl hh))
    m (belongs (by omega) (by omega))
  unfold good at h
  rwa [show n-m=k by omega] at h

theorem sample : (numbers 91 99).map (target 121) =
    [27,60,144,228,315,426,555,657,750] := by decide +kernel

end OrchardDeepCut
#print axioms OrchardDeepCut.checked
#print axioms OrchardDeepCut.certified
#print axioms OrchardDeepCut.sample
