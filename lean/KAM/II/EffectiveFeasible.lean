import KAM.II.EffectiveExponents

/-! Feasibility of all inequalities with polynomial schedules. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Newton Filter
variable {τ C r s : ℝ} {W : ℕ}

theorem cost_final (hw : 2000 ≤ (W:ℝ)) (he : 1+2*Real.exp (2*Real.pi) ≤ W)
    {m j : ℕ} (hm : j+1 ≤ m) :
    (W:ℝ)^j * tiny W m * tiny W m ≤ tiny W m / 2 / Real.exp (2*Real.pi) := by
  have h₀ : 0 < (W:ℝ) := by linarith
  have h₁ := tiny_pos h₀ m
  rw [le_div_iff₀ (Real.exp_pos _),le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have h₂ := spend (by linarith : 1 ≤ (W:ℝ)) hm
  rw [pow_succ] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (show 2 * Real.exp (2*Real.pi) ≤ (W:ℝ) by linarith)
    (show 0 ≤ (W:ℝ)^j * tiny W m * tiny W m by positivity)
  linarith [mul_le_mul_of_nonneg_right h₂ h₁.le]

theorem polynomial_plan (ht : 0 ≤ τ) (hc : 0 < C) (hs : 0 ≤ s) (r : ℝ) :
    ∀ᶠ W : ℕ in atTop, Plan τ C r s W (W^2) (W^2) (W^steps τ r s) (tiny W (order τ r s)) := by
  let m := order τ r s
  have hm : 20 ≤ m := by unfold m order;omega
  have large (x : ℝ) : ∀ᶠ W : ℕ in atTop, x ≤ (W:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)
  filter_upwards [large 2000,large (1+2*Real.exp (2*Real.pi)),large (4*Real.exp (4*Real.pi)),
    large (C*128^τ),large (factor τ C s),large (Shell.conversion s),exp_tiny (m+1),
    exp_cost_small m] with W hw he hb hc' hf hconv ht' hcost
  have h₀ : 1 ≤ (W:ℝ) := by linarith
  have hx := zero_lt_one.trans_le h₀
  have hW : 0 < W := by exact_mod_cast hx
  have hd := tiny_pos hx m
  have hd' : tiny W m ≤ 1 := by simpa using spend h₀ (Nat.zero_le m)
  have hgeo : (1/2:ℝ)^(W^2) ≤ tiny W m := by
    exact (geotail W).trans ((Real.exp_le_exp.mpr (by nlinarith :
      -(W:ℝ)^2/2 ≤ -(W:ℝ)/64)).trans (ht'.trans (tiny_mono h₀ (Nat.le_succ m))))
  obtain ⟨hu,hR,hmean,hM⟩ := small_scalar hw he hb hd hgeo
  have hp := input_small hw (by omega : 3 ≤ m) hu
  have henv := width_small hw
  refine ⟨hW,by positivity,by positivity,hd,henv.1,?_,hp.1,hp.2,?_,?_,hcost,?_,
    step_size h₀ hf,finish_size h₀ hs hconv hd hu rfl⟩
  · refine (Real.exp_le_exp.mpr (show -((width W-Shell.radius (W^2:ℕ))*↑(W^2:ℕ)) ≤
      -(W:ℝ)/64 by linarith [henv.2])).trans (ht'.trans ?_)
    change tiny W (m+1) ≤ tiny W m / 2
    rw [tiny,tiny,pow_succ,mul_inv,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  · exact hR.trans ((spend_small hw (by omega : 4+1 ≤ m)).trans (by norm_num))
  · exact hmean.trans ((spend_small hw (by omega : 5+1 ≤ m)).trans (by norm_num))
  · have hi : 0 ≤ inputError (tiny W m) := by unfold inputError;positivity
    have hj : 0 ≤ slopeError (W^2) (tiny W m) := by unfold slopeError;positivity
    have hk : 0 ≤ bandCost W := by unfold bandCost;positivity
    exact (step_bound hw hd hd' (scale_square ht hc h₀ hc') hj hR hmean hk hM hi hu).trans
      (cost_final hw he (by unfold m order;omega))

end KAM.II.Effective
