import KAM.III.PositiveScales

/-! Polynomial cutoff and the model-lift version of the positive window. -/
noncomputable section
namespace KAM.III.Positive
open KAM.I.Strip KAM.II.Packet MeasureTheory Set
open scoped ComplexConjugate

def degreeBand (B : ℕ) : Finset ℤ := Finset.Icc (-(B:ℤ)) (B:ℤ)

def trig (B : ℕ) (c : ℤ → ℂ) (z : ℝ) : ℝ := (poly (degreeBand B) c z).re
def trigD (B : ℕ) (c : ℤ → ℂ) (z : ℝ) : ℝ :=
  (poly (degreeBand B) (fun n => c n*mode n) z).re

theorem poly_deriv (S : Finset ℤ) (c : ℤ → ℂ) (z : ℝ) :
    HasDerivAt (poly S c) (poly S (fun n => c n*mode n) z) z := by
  have h (n : ℤ) : HasDerivAt (fun y : ℝ => c n*wave n y)
      (c n*mode n*wave n z) z := by
    simpa only [mul_assoc] using ((KAM.II.wave_deriv_lag n (z:ℂ)).comp_ofReal).const_mul (c n)
  exact HasDerivAt.fun_sum (fun n _ => h n)

theorem trig_deriv (B : ℕ) (c : ℤ → ℂ) (z : ℝ) :
    HasDerivAt (trig B c) (trigD B c z) z :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt z (poly_deriv _ _ z)

theorem trig_periodic (B : ℕ) (c : ℤ → ℂ) : Function.Periodic (trig B c) 1 := by
  intro z
  unfold trig poly
  simp only [Complex.ofReal_add,Complex.ofReal_one,KAM.II.wave_period_lag]

theorem trigD_continuous (B : ℕ) (c : ℤ → ℂ) : Continuous (trigD B c) :=
  Complex.continuous_re.comp (poly_continuous _ _)

theorem trig_derivative_bound {B : ℕ} {c : ℤ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ z : ℝ, (poly (degreeBand B) c z).im = 0)
    (hs : ∀ z : ℝ, |trig B c z| ≤ M) (z : ℝ) :
    |trigD B c z| ≤ 3*unitSlope*M*((B:ℝ)+1)^2 := by
  let S := degreeBand B
  have hc (n : ℤ) (hn : n ∈ S) : ‖c n‖ ≤ M := by
    have hnorm (u : ℝ) : ‖poly S c u‖ ≤ M := by
      have he : (trig B c u : ℂ) = poly S c u := by
        apply Complex.ext <;> simp [trig,S,hr u]
      rw [← he,Complex.norm_real,Real.norm_eq_abs]
      exact hs u
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=1) (f:=fun u => poly S c u * conj (wave n u)) (C:=M) (fun u _ => by
        rw [norm_mul, Complex.norm_conj,wave_real,mul_one]
        exact hnorm u)
    rw [poly_inner S c hn] at hi
    simpa using hi
  have hn (n : ℤ) (h : n ∈ S) : |(n:ℝ)| ≤ B := by
    change n ∈ Finset.Icc (-(B:ℤ)) (B:ℤ) at h
    exact_mod_cast (abs_le.mpr (Finset.mem_Icc.mp h) : |n| ≤ (B:ℤ))
  have hterm (n : ℤ) (h : n ∈ S) : ‖c n*mode n*wave n z‖ ≤ M*unitSlope*(B:ℝ) := by
    rw [norm_mul,norm_mul,wave_real,mul_one,norm_mode]
    have hU : unitSlope = 2*Real.pi := by simp [unitSlope]
    rw [hU]
    calc
      _ ≤ M*(2*Real.pi*(B:ℝ)) := mul_le_mul (hc n h)
        (mul_le_mul_of_nonneg_left (hn n h) (by positivity)) (by positivity) hM
      _ = _ := by ring
  have hcard : (S.card:ℝ) = 2*(B:ℝ)+1 := by
    have he : S.card = 2*B+1 := by
      dsimp [S,degreeBand]
      rw [Int.card_Icc]
      omega
    exact_mod_cast he
  have h₁ : |trigD B c z| ≤ ‖∑ n ∈ S, c n*mode n*wave n z‖ :=
    Complex.abs_re_le_norm _
  refine h₁.trans ((norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_))
  simp only [Finset.sum_const,nsmul_eq_mul,hcard]
  have hn' : (2*(B:ℝ)+1)*B ≤ 3*((B:ℝ)+1)^2 := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) B,sq_nonneg (B:ℝ)]
  have h := mul_le_mul_of_nonneg_left hn' (show 0 ≤ unitSlope*M by unfold unitSlope; positivity)
  nlinarith only [h]

def lowAmplitude (χ : ℝ → ℝ) (B U : ℕ) (c : ℤ → ℂ) (κ x : ℝ) : ℝ :=
  1-χ (trig B c ((U:ℝ)*x)/κ)

def lowAmplitudeD (dχ : ℝ → ℝ) (B U : ℕ) (c : ℤ → ℂ) (κ x : ℝ) : ℝ :=
  -(dχ (trig B c ((U:ℝ)*x)/κ)*(trigD B c ((U:ℝ)*x)*(U:ℝ)/κ))

theorem lowAmplitude_deriv {χ dχ : ℝ → ℝ} (hχ : ∀ x, HasDerivAt χ (dχ x) x)
    (B U : ℕ) (c : ℤ → ℂ) (κ x : ℝ) :
    HasDerivAt (lowAmplitude χ B U c κ) (lowAmplitudeD dχ B U c κ x) x := by
  have h₀ : HasDerivAt (fun x : ℝ => (U:ℝ)*x) (U:ℝ) x := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul (U:ℝ)
  have h₁ := ((trig_deriv B c ((U:ℝ)*x)).comp x h₀).div_const κ
  convert ((hasDerivAt_const x (1:ℝ)).sub ((hχ _).comp x h₁)) using 1 <;>
    first | rfl | simp [lowAmplitudeD]

theorem lowAmplitude_periodic (χ : ℝ → ℝ) (B U : ℕ) (c : ℤ → ℂ) (κ : ℝ) :
    Function.Periodic (lowAmplitude χ B U c κ) 1 := by
  intro x
  unfold lowAmplitude
  have h := (trig_periodic B c).nat_mul U ((U:ℝ)*x)
  rw [mul_add,mul_one,show ((U:ℝ)*x + (U:ℝ)) = (U:ℝ)*x + U*(1:ℝ) by ring,h]

theorem support_cutoff {χ : ℝ → ℝ} (hχ : ∀ y, 3 ≤ |y| → χ y = 1)
    (B U : ℕ) (c : ℤ → ℂ) {κ : ℝ} (hκ : 0 < κ) {q : ℝ}
    (hq : q ∈ tsupport (lowAmplitude χ B U c κ)) :
    |trig B c ((U:ℝ)*q)| ≤ 3*κ := by
  have hcont : Continuous (fun q => |trig B c ((U:ℝ)*q)|) :=
    (Complex.continuous_re.comp (poly_continuous _ _)).comp (continuous_const.mul continuous_id) |>.abs
  have hs : Function.support (lowAmplitude χ B U c κ) ⊆
      {q : ℝ | |trig B c ((U:ℝ)*q)| ≤ 3*κ} := by
    intro x hx
    by_contra h
    have h' : 3 ≤ |trig B c ((U:ℝ)*x)/κ| := by
      rw [abs_div,abs_of_pos hκ]
      exact (le_div_iff₀ hκ).2 (le_of_not_ge h)
    exact (show lowAmplitude χ B U c κ x ≠ 0 from hx) (by simp [lowAmplitude,hχ _ h'])
  exact closure_minimal hs (isClosed_le hcont continuous_const) hq

end KAM.III.Positive
