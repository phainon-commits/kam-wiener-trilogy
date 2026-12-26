import KAM.I.JetCap

/-! The order-j top coefficient in the low and high waves. -/
noncomputable section
namespace KAM.I.Jet
open Strip

def phase : ℂ := -mode 1

def pair (p : ℤ) (x y : ℝ) (t : ℝ) (k : ℤ) : ℂ :=
  if k = 1 ∨ k = -1 then x else if k = p ∨ k = -p then (t:ℂ)*y else 0

def LowRows (r : ℤ) (a : ℝ → Coeffs) (j : ℕ) (u : ℝ) : Prop :=
  ∀ i : ℕ, i < j → Front r (fun t => a t (i+1)) (i+1) (-(phase^i))
    (if i=0 then u else 0) 0

variable {p : ℤ} {x y u : ℝ} {a : ℝ → Coeffs} {n j : ℕ}

theorem LowRows.exponential (h : LowRows p a j u) (hu : 0 ≤ u) (hj : j < n)
    (k : ℤ) (hk : 0 ≤ k) :
    Front p (fun t => expCoeff (mode k • a t) 0 n j) j (phase^j)
      (((k:ℝ)*u)^j / j.factorial) 0 := by
  refine (exp_front (d := 0) (x := (k:ℝ)*u) (Z := phase) (by positivity) hj
    (a := fun t => mode k • a t) ?_).weaken ?_ ?_
  · intro i hi
    have h1 := (h i hi).scale (-phase) (show 0 ≤ (k:ℝ) by exact_mod_cast hk)
    have hm : -phase * ((k:ℝ):ℂ) = mode k := by
      simp [phase,mode]
      ring
    rw [hm,neg_mul_neg,← pow_succ',mul_zero] at h1
    by_cases e : i = 0
    · simpa only [if_pos e,Pi.smul_apply] using h1
    · simpa only [if_neg e,mul_zero,Pi.smul_apply] using h1
  · simp
  · exact le_rfl

theorem LowRows.bound (h : LowRows p a j u) (hj : j < n) (k : ℤ) :
    Cap p (fun t => expCoeff (mode k • a t) 0 n j) j :=
  Cap.exp (a := fun t => mode k • a t) hj 0 (fun i hi => (h i hi).cap.scale _)

def waveRow (p : ℤ) (x y : ℝ) (a : ℝ → Coeffs) (n j : ℕ) (k : ℤ) : Family :=
  fun t => waveCoeff (pair p x y t) (a t) n k j

theorem low_spike (hx : 0 ≤ x) (hu : 0 ≤ u) (hj : j < n) (h : LowRows (p-1) a j u) :
    Front (p-1) (waveRow p x y a n j 1) (j+1) (phase^j)
      (x*(u^j / j.factorial)) 0 := by
  have e := Front.lowTerm (k := 1) hx (by positivity) (h.exponential hu hj 1 (by decide))
  unfold waveRow waveCoeff
  simpa [pair,add_comm] using e

theorem high_spike (hp : 1 < p) (hy : 0 ≤ y) (hu : 0 ≤ u) (hj : j < n)
    (h : LowRows (p-1) a j u) :
    Front (p-1) (waveRow p x y a n j p) (j+1) (phase^j)
      0 (y*(((p:ℝ)*u)^j / j.factorial)) := by
  have e := Front.highTerm (k := p) hy (by positivity) (h.exponential hu hj p (by omega))
  rw [show p-(p-1)+j=(j:ℤ)+1 by omega] at e
  unfold waveRow waveCoeff
  simpa [pair,show p ≠ 1 by omega,show p ≠ -1 by omega] using e

end KAM.I.Jet
