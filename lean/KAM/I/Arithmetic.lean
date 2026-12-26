import KAM.I.TwoScale
import KAM.I.Envelope
import KAM.I.CoeffTails

/-! Arithmetic of the actual rotation. We include index zero with value zero. -/
noncomputable section
namespace KAM.I.Strip

def K (ω A : ℝ) (q : ℕ) : ℝ := (q:ℝ)^(-A) / (chord ω q)^2

def phi (ω A x : ℝ) : ℝ := ⨆ q : ℕ, if x ≤ (q:ℝ) then K ω A q else 0

def Z (ω A ν L : ℝ) : ℝ := L^(A/2) * Real.sqrt (phi ω A ν)

variable {ω A x ν L γ τ : ℝ}

theorem wave_nat (ω : ℝ) (q : ℕ) : wave q ω = (wave 1 ω)^q := by
  induction q with
  | zero => simp [wave, mode]
  | succ q ih => rw [pow_succ, Nat.cast_add, Nat.cast_one, wave_add, ih]

theorem chord_nat (ω : ℝ) (q : ℕ) : chord ω q = Coeff.divisor (wave 1 ω) q := by
  rw [chord, symbol, wave_nat, Coeff.divisor]

theorem abs_cast (k : ℤ) : (k.natAbs:ℝ) = |(k:ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem chord_abs (ω : ℝ) (k : ℤ) : chord ω k.natAbs = chord ω k := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 k with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, chord_neg]

theorem K_kernel (ω A : ℝ) : K ω A = Coeff.kernelWeight (wave 1 ω) A := by
  funext q
  rw [K, Coeff.kernelWeight, chord_nat]

theorem K_ratio (ω A : ℝ) (q : ℕ) : K ω A q = ((chord ω q)⁻¹)^2 / (q:ℝ)^A := by
  rw [K, Real.rpow_neg (Nat.cast_nonneg _), inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_comm]

@[simp] theorem K_zero (ω A : ℝ) : K ω A 0 = 0 := by
  simp [K, chord, symbol, wave, mode]

theorem K_nonneg (ω A : ℝ) (q : ℕ) : 0 ≤ K ω A q := by unfold K; positivity

theorem K_pos (hω : Irrational ω) (A : ℝ) {q : ℕ} (hq : 0 < q) : 0 < K ω A q := by
  have hd : 0 < chord ω q := chord_pos hω (by exact_mod_cast hq.ne')
  unfold K
  positivity

theorem K_weight (ω A : ℝ) : Envelope.Weight (K ω A) := ⟨K_zero _ _,K_nonneg _ _⟩

theorem H_eq_K (ω A : ℝ) (n : ℕ) : Envelope.H n (K ω A) = K ω (A-n) := by
  funext q
  rcases Nat.eq_zero_or_pos q with hq|hq
  · simp [hq, Envelope.H]
  rw [Envelope.H, K, K, ← mul_div_assoc, ← Real.rpow_natCast (q:ℝ) n]
  congr 1
  rw [← Real.rpow_add (by positivity)]
  congr 1
  ring

theorem phi_bdd (h : BddAbove (Set.range (K ω A))) (x : ℝ) :
    BddAbove (Set.range fun q : ℕ => if x ≤ (q:ℝ) then K ω A q else 0) := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,?_⟩
  rintro _ ⟨q,rfl⟩
  dsimp only
  split
  · exact hB (Set.mem_range_self q)
  · exact (K_nonneg _ _ 0).trans (hB (Set.mem_range_self 0))

theorem le_phi (h : BddAbove (Set.range (K ω A))) {q : ℕ} (hq : x ≤ (q:ℝ)) :
    K ω A q ≤ phi ω A x := by
  have hc := le_ciSup (phi_bdd h x) q
  rw [if_pos hq] at hc
  exact hc

theorem phi_pos (hω : Irrational ω) (h : BddAbove (Set.range (K ω A))) (x : ℝ) :
    0 < phi ω A x := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max x 0)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hq
  exact (K_pos hω A (by exact_mod_cast h₂)).trans_le (le_phi h h₁.le)

theorem Z_pos (hω : Irrational ω) (h : BddAbove (Set.range (K ω A))) (ν : ℝ)
    (hL : 0 < L) : 0 < Z ω A ν L :=
  mul_pos (Real.rpow_pos_of_pos hL _) (Real.sqrt_pos_of_pos (phi_pos hω h ν))

theorem Z_mono (ω ν : ℝ) (hA : 0 ≤ A) (hx : 0 ≤ x) (h : x ≤ L) :
    Z ω A ν x ≤ Z ω A ν L :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx h (by positivity)) (Real.sqrt_nonneg _)

theorem Z_bound (hω : Irrational ω) (h : BddAbove (Set.range (K ω A)))
    {k : ℤ} (hk : k ≠ 0) (hv : ν ≤ |(k:ℝ)|) :
    (chord ω k)⁻¹ ≤ Z ω A ν |(k:ℝ)| := by
  have hl := le_phi h (x := ν) (q := k.natAbs) (by rwa [abs_cast])
  rw [K_ratio, chord_abs, abs_cast] at hl
  have hp : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  apply le_of_sq_le_sq _ (Z_pos hω h ν hp).le
  rw [Z, mul_pow, rpow_half_sq hp.le, Real.sq_sqrt (phi_pos hω h _).le]
  exact (div_le_iff₀' (by positivity)).mp hl

theorem Z_mul (ω A ν : ℝ) {u L : ℝ} (hu : 0 ≤ u) (hL : 0 ≤ L) :
    Z ω A ν (u*L) = u^(A/2)*Z ω A ν L := by
  rw [Z, Z, Real.mul_rpow hu hL, mul_assoc]

end KAM.I.Strip
