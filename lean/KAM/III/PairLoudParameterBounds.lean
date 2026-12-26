import KAM.III.PairLoudBlockScales

noncomputable section
namespace KAM.III.History.LoudPhase
open KAM.III.History.Loud

def chooseH (A U : ℝ) : ℕ := ⌈A*U^χ⌉₊

theorem chooseH_bounds {A U : ℝ} (hA : 1 ≤ A) (hU : 1 ≤ U) :
    A*U^χ ≤ chooseH A U ∧ (chooseH A U:ℝ) ≤ 2*A*U^χ := by
  unfold chooseH
  have hχ := parameter_margins.1.le
  have h₀ : 1 ≤ A*U^χ := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hU hχ)
  have h₁ := Nat.ceil_lt_add_one (zero_le_one.trans h₀)
  refine ⟨Nat.le_ceil _,?_⟩
  linarith only [h₀,h₁]

theorem CenterData.M_scale (d : CenterData) {A : ℝ} (hA : 1 ≤ A)
    (hV : d.V ≤ d.U) (hH : d.H=(chooseH A d.U:ℤ)) :
    A*(d.U:ℝ)^(1+χ) ≤ d.M ∧ (d.M:ℝ) ≤ 3*A*(d.U:ℝ)^(1+χ) := by
  have hU : 0 < (d.U:ℝ) := by exact_mod_cast d.Upos
  have hU₁ : 1 ≤ (d.U:ℝ) := by exact_mod_cast (show 1 ≤ d.U from Int.add_one_le_of_lt d.Upos)
  have hV' : (d.V:ℝ) ≤ d.U := by exact_mod_cast hV
  have hV₀ : 0 ≤ (d.V:ℝ) := by exact_mod_cast d.Vpos.le
  have h₀ : 1 ≤ A*(d.U:ℝ)^χ := one_le_mul_of_one_le_of_one_le hA
    (Real.one_le_rpow hU₁ parameter_margins.1.le)
  have hpow : (d.U:ℝ)^(1+χ)=(d.U:ℝ)^χ*d.U := by
    rw [add_comm,Real.rpow_add hU,Real.rpow_one]
  have hH' : (d.H:ℝ)=chooseH A d.U := by exact_mod_cast hH
  obtain ⟨hl,hh⟩ := chooseH_bounds hA hU₁
  unfold CenterData.M
  push_cast
  rw [hpow,hH']
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right hl hU.le,hV₀]
  · nlinarith only [mul_le_mul_of_nonneg_right hh hU.le, mul_le_mul_of_nonneg_right h₀ hU.le,hV']

theorem CenterData.c_scale (d : CenterData) (hH : 1 ≤ d.H) (hV : d.V ≤ d.U)
    (hh₀ : 0 ≤ d.h) (hh : d.h ≤ d.m) :
    (d.m:ℝ)/(2*d.U) ≤ d.c ∧ d.c ≤ 2*(d.m:ℝ)/d.U := by
  have hU : 0 < (d.U:ℝ) := by exact_mod_cast d.Upos
  have hM : 0 < (d.M:ℝ) := by exact_mod_cast d.Mpos
  have hm : 0 < (d.m:ℝ) := by exact_mod_cast d.mpos
  have hH' : 1 ≤ (d.H:ℝ) := by exact_mod_cast hH
  have hV' : (d.V:ℝ) ≤ d.U := by exact_mod_cast hV
  have hV₀ : 0 ≤ (d.V:ℝ) := by exact_mod_cast d.Vpos.le
  have hh' : (d.h:ℝ) ≤ d.m := by exact_mod_cast hh
  have hh₀' : 0 ≤ (d.h:ℝ) := by exact_mod_cast hh₀
  unfold CenterData.c
  constructor
  · apply (div_le_div_iff₀ (by positivity) hM).mpr
    unfold CenterData.M CenterData.a
    push_cast
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH' hU.le) hm.le
    have H' := mul_le_mul_of_nonneg_right hV' hm.le
    nlinarith only [H,H',mul_nonneg hh₀' hU.le]
  · apply (div_le_div_iff₀ hM hU).mpr
    unfold CenterData.M CenterData.a
    push_cast
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH' hU.le) hm.le
    have H' := mul_le_mul_of_nonneg_right hh' hU.le
    nlinarith only [H,H',mul_nonneg hV₀ hm.le]

end KAM.III.History.LoudPhase
