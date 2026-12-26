import KAM.II.EnvelopeScale
import KAM.II.ResidueSpacing
import KAM.II.PrefixBudget

/-! Two competing bounds before the last observed convergent. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

def oldExponent (τ r : ℝ) := max 0 (2-(r-2)/τ)

theorem oldExponent_nn (τ r : ℝ) : 0 ≤ oldExponent τ r := le_max_left _ _

variable {ω τ γ r s : ℝ} {N i : ℕ}

theorem Assumptions.old_le (h : Assumptions ω τ γ r s) :
    oldExponent τ r ≤ 1 ∧ oldExponent τ r * (r-s) ≤ 4 := by
  have ht := zero_lt_one.trans_le h.tau
  have hu : oldExponent τ r ≤ 1/τ := by
    unfold oldExponent
    apply max_le (by positivity)
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ ht]
    linarith [h.regular]
  refine ⟨hu.trans ((div_le_one ht).mpr h.tau),?_⟩
  by_cases hr : 2*τ+2 ≤ r
  · have he : oldExponent τ r = 0 :=
      max_eq_left (sub_nonpos.mpr ((le_div_iff₀ ht).mpr (by linarith)))
    rw [he,zero_mul]
    norm_num
  apply (mul_le_mul_of_nonneg_right hu (by linarith [h.weight] : 0 ≤ r-s)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ ht]
  linarith only [h.tau,hr,h.out]

theorem curvature_identity (ω r : ℝ) {i : ℕ} (hi : 0 < i) :
    (i:ℝ)^2*K ω r i = ((chord ω i)⁻¹)^2*(i:ℝ)^(2-r) := by
  rw [K_ratio,Real.rpow_sub (by positivity),Real.rpow_two]
  ring

namespace Window
variable (w : Window ω N)

theorem old_row (h : Assumptions ω τ γ r s) (hi : 0 < i) (hiP : i < w.P) :
    (i:ℝ)^2 * K ω r i ≤ maxDivisor γ * (w.P:ℝ)^(oldExponent τ r) := by
  have ht := zero_lt_one.trans_le h.tau
  have hx : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have hx' := zero_lt_one.trans_le hx
  have hp := w.Ppos
  have hc := maxDivisor_pos γ
  let d := 2-(r-2)/τ
  have he : τ*d = 2*τ+2-r := by unfold d;field_simp;ring
  have he' : d ≤ oldExponent τ r := le_max_right _ _
  rw [curvature_identity ω r hi]
  rcases le_total ((i:ℝ)^τ) (w.P:ℝ) with hu|hu
  · apply (mul_le_mul_of_nonneg_right (h.inv_sq hi)
      (Real.rpow_nonneg hx'.le (2-r))).trans
    rw [mul_assoc,← Real.rpow_add hx',show 2*τ+(2-r)=τ*d by linarith,Real.rpow_mul hx'.le]
    apply mul_le_mul (le_max_right _ _) _ (by positivity) hc.le
    exact (Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hx ht.le) he').trans
      (Real.rpow_le_rpow (by positivity) hu (oldExponent_nn ..))
  have hb := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (w.inv_before hi hiP) 2
  apply (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hx'.le (2-r))).trans
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (maxDivisor_ge γ))
  have hd : d-2 ≤ 0 := by linarith [h.old_le.1]
  rw [show 2-r=τ*(d-2) by linarith,Real.rpow_mul hx'.le]
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp hu hd) (sq_nonneg _)).trans
  rw [← Real.rpow_two,← Real.rpow_add hp,add_sub_cancel]
  exact Real.rpow_le_rpow_of_exponent_le w.Pge he'

end Window
end KAM.II
