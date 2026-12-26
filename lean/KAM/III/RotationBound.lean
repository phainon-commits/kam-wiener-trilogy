import KAM.III.RotationPhysicalJets

/-! Derivative budgets shared by the transport stages, measured against
the current finite prefix width. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II

theorem evalJet_scaled_bound {f : Strip.Seq} {L : ℕ} (hL : 0 < L)
    {a M : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hf : Mem (a/L) f) (hb : size (a/L) f ≤ M)
    {n k : ℕ} (hk : k ≤ n) (x : ℝ) :
    |rotationScaledJet (L:ℝ) (fun j => evalJet f j x) k| ≤ (((n:ℝ)+1)/a)^n*M := by
  let S : ℝ := L
  let σ := a/(S*((n:ℝ)+1))
  have hS : 0 < S := Nat.cast_pos.mpr hL
  have hs : 0 < σ := by dsimp [σ]; positivity
  have he : S*σ = a/((n:ℝ)+1) := by dsimp [σ]; field_simp
  have hσ : 0 ≤ a/S-(k:ℝ)*σ := by
    have hm := mul_le_mul_of_nonneg_right
      (show (k:ℝ) ≤ (n:ℝ)+1 by exact_mod_cast hk.trans (Nat.le_succ n)) hs.le
    have heq : ((n:ℝ)+1)*σ = a/S := by dsimp [σ]; field_simp
    linarith [hm.trans_eq heq]
  obtain ⟨hm,hm'⟩ := fourierJet_strip hs hf k
  have hX : |evalJet f k x| ≤ σ⁻¹^k*M := by
    exact (Complex.abs_re_le_norm _).trans ((hm.eval_bound (z := (x:ℂ))
      (by simpa using hσ)).trans (hm'.trans (mul_le_mul_of_nonneg_left hb (by positivity))))
  unfold rotationScaledJet
  rw [abs_div,abs_of_pos (pow_pos hS _)]
  have hM : 0 ≤ M := (size_nonneg _ _).trans hb
  have hnum : (((n:ℝ)+1)/a)^k ≤ (((n:ℝ)+1)/a)^n :=
    pow_le_pow_right₀ ((le_div_iff₀ ha).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])) hk
  have hratio : σ⁻¹/S = ((n:ℝ)+1)/a := by
    dsimp [σ]
    field_simp
  calc
    _ ≤ (σ⁻¹^k*M)/S^k := div_le_div_of_nonneg_right hX (pow_nonneg hS.le _)
    _ = (((n:ℝ)+1)/a)^k*M := by rw [← hratio,div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum hM
def scaledCurvatureBound (X : ℝ) : ℝ :=
  2*X+7*(2*X)^2+12*(2*X)^3+6*(2*X)^4

theorem scaledCurvatureJet_bound {S X : ℝ} {a : ℕ → ℝ} (hS : 0 < S)
    (hX : 0 ≤ X) (hA : 1/2 ≤ a 0)
    (ha : ∀ k ∈ Finset.Icc 1 4, |a k/S^k| ≤ X) {j : ℕ} (hj : j ≤ 3) :
    |scaledCurvatureJet S a j| ≤ scaledCurvatureBound X := by
  have ha0 : 0 < a 0 := by linarith
  let q := fun k => a k/S^k/a 0
  have hq (k : ℕ) (hk : k ∈ Finset.Icc 1 4) : |q k| ≤ 2*X := by
    dsimp [q]
    rw [abs_div,abs_of_pos ha0]
    apply (div_le_iff₀ ha0).2
    exact (ha k hk).trans (by nlinarith [mul_nonneg hX (show 0 ≤ 2*a 0-1 by linarith)])
  have hsum {a b c : ℝ} : |a-b+c| ≤ |a|+|b|+|c| :=
    (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
  have h₁ := hq 1 (by decide)
  have h₂ := hq 2 (by decide)
  have h₃ := hq 3 (by decide)
  have h₄ := hq 4 (by decide)
  interval_cases j
  · have he : scaledCurvatureJet S a 0 = q 1 := by
      unfold scaledCurvatureJet curvatureJet slopeRatio q
      field_simp [hS.ne',ha0.ne']
      field_simp [hS.ne',ha0.ne']
      ring
    rw [he]
    exact h₁.trans (by
      unfold scaledCurvatureBound
      nlinarith [sq_nonneg (2*X),pow_nonneg hX 3,pow_nonneg hX 4])
  · have he : scaledCurvatureJet S a 1 = q 2-(q 1)^2 := by
      unfold scaledCurvatureJet curvatureJet slopeRatio q
      field_simp [hS.ne',ha0.ne']
      field_simp [hS.ne',ha0.ne']
    rw [he]
    have ht := abs_sub (q 2) ((q 1)^2)
    rw [abs_pow] at ht
    have ht' := add_le_add h₂ (pow_le_pow_left₀ (abs_nonneg _) h₁ 2)
    exact (ht.trans ht').trans (by
      unfold scaledCurvatureBound
      nlinarith [sq_nonneg (2*X),pow_nonneg hX 3,pow_nonneg hX 4])
  · have he : scaledCurvatureJet S a 2 = q 3-3*q 1*q 2+2*(q 1)^3 := by
      unfold scaledCurvatureJet curvatureJet slopeRatio q
      field_simp [hS.ne',ha0.ne']
      field_simp [hS.ne',ha0.ne']
    rw [he]
    have ht := hsum (a := q 3) (b := 3*q 1*q 2) (c := 2*(q 1)^3)
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3),abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_pow] at ht
    have ht' := add_le_add (add_le_add h₃ (mul_le_mul
      (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 3)) h₂ (abs_nonneg _) (by positivity)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h₁ 3) (by norm_num : (0:ℝ) ≤ 2))
    exact (ht.trans ht').trans (by
      unfold scaledCurvatureBound
      nlinarith [sq_nonneg (2*X),pow_nonneg hX 3,pow_nonneg hX 4])
  · have he : scaledCurvatureJet S a 3 = q 4-4*q 1*q 3-3*(q 2)^2+12*(q 1)^2*q 2-6*(q 1)^4 := by
      unfold scaledCurvatureJet curvatureJet slopeRatio q
      field_simp [hS.ne',ha0.ne']
      field_simp [hS.ne',ha0.ne']
    rw [he]
    have ht : |q 4-4*q 1*q 3-3*(q 2)^2+12*(q 1)^2*q 2-6*(q 1)^4| ≤
      |q 4|+|4*q 1*q 3|+|3*(q 2)^2|+|12*(q 1)^2*q 2|+|6*(q 1)^4| :=
      (abs_sub _ _).trans (add_le_add_left
        ((hsum (a := q 4-4*q 1*q 3) (b := 3*(q 2)^2) (c := 12*(q 1)^2*q 2)).trans
          (add_le_add_left (add_le_add_left (abs_sub _ _) _) _)) _)
    have ht' : |q 4-4*q 1*q 3-3*(q 2)^2+12*(q 1)^2*q 2-6*(q 1)^4| ≤
      |q 4|+4*|q 1| *|q 3|+3*|q 2|^2+12*|q 1|^2*|q 2|+6*|q 1|^4 := by
      simpa only [abs_mul,abs_pow,abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num),
        abs_of_nonneg (show (0:ℝ) ≤ 3 by norm_num),abs_of_nonneg (show (0:ℝ) ≤ 12 by norm_num),
        abs_of_nonneg (show (0:ℝ) ≤ 6 by norm_num)] using ht
    refine ht'.trans ?_
    unfold scaledCurvatureBound
    calc
      _ ≤ 2*X+4*(2*X)*(2*X)+3*(2*X)^2+12*(2*X)^2*(2*X)+6*(2*X)^4 := by gcongr
      _ = _ := by ring

end KAM.III





