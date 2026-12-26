import KAM.II.ActualLimit

/-! A vanishing linear tail makes the actual truncation errors uniformly small. -/
noncomputable section
namespace KAM.II
open KAM.I Shell Filter Topology
open Wiener (X proj)
variable {ω τ γ C r s V : ℝ}

theorem vanishing_major (a : Assumptions ω τ γ r s)
    (hk : Tendsto (Strip.K ω (r-s)) atTop (𝓝 0)) (hv : 0 < V) :
    ∃ z : ℝ, 0 < z ∧ Strip.TwoMajorant ω (r-s) (r-s) V z := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hk.eventually (gt_mem_nhds hv))
  let R := max 1 ((γ⁻¹)^2 * (J:ℝ)^(r-s) / V)
  have hR : 1 ≤ R := le_max_left _ _
  have hR' := zero_lt_one.trans_le hR
  refine ⟨R⁻¹,by positivity,?_⟩
  intro q hq
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [sub_self,Real.rpow_zero,mul_one,Real.inv_rpow hR'.le,Real.rpow_neg hR'.le,inv_inv]
  by_cases hb : J ≤ q
  · have hx : Strip.K ω (r-s) q ≤ V := (hJ q hb).le
    rw [Strip.K_ratio] at hx
    exact ((div_le_iff₀ (by positivity)).mp hx).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hv.le)
  have hx := a.kernel_le q
  rw [Strip.K_ratio] at hx
  have hy : R ≤ R^(r-s) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR (show 1 ≤ r-s by linarith [a.weight])
  refine ((div_le_iff₀ (by positivity)).mp hx).trans ?_
  calc
    _ ≤ (γ⁻¹)^2 * (J:ℝ)^(r-s) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hp.le (Nat.cast_le.mpr (by omega)) (by linarith [a.weight])) (sq_nonneg _)
    _ ≤ V * R := (div_le_iff₀' hv).mp (le_max_right _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hy.trans (le_add_of_nonneg_left (by positivity))) hv.le

theorem uniform_truncation (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (hk : Tendsto (Strip.K ω (r-s)) atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ f : X, ‖f‖ ≤ small τ C r →
      ‖actual ω r s (proj j f) - actual ω r s f‖ ≤ ε * ‖f‖ := by
  have hp := shellCost_pos r s
  let V := ε / (2*shellCost r s)
  have hv : 0 < V := by unfold V;positivity
  obtain ⟨z,hz,hm⟩ := vanishing_major a hk hv
  have hl : Tendsto (fun n : ℕ => level n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨n,hn⟩ := (hl.eventually (eventually_ge_atTop (1/z))).exists
  have hn' : 1 ≤ z * level (n+1) := by
    apply (div_le_iff₀' hz).mp
    exact hn.trans (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (Nat.le_succ _))
  filter_upwards [eventually_ge_atTop (Fit.size n)] with j hj
  intro f hf
  refine (actual_integer a h (small_pos τ h.positive r) le_rfl hf hv hz hm n hn' hj).trans ?_
  rw [← mul_assoc,← mul_assoc,show 2 * shellCost r s * V = ε from
    mul_div_cancel₀ ε (by positivity)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _)) he.le

end KAM.II
