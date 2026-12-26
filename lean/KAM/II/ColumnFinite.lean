import KAM.II.ColumnSingle
import KAM.II.RealCosine

/-! Comparison of strip costs and input norms. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

theorem finite_source {D : ℝ} (hL : 0 < L) (hp : proj L H = H)
    (h : ∀ i, Jet.unpack r H i ≠ 0 → 1 ≤ D * Wiener.weight r i) :
    size (2/L) (Jet.unpack r H) ≤ Real.exp (4*Real.pi) * D * ‖H‖ := by
  have he := Jet.proj_support r L H
  rw [hp] at he
  have hu : Summable (fun i => Wiener.weight r i * ‖Jet.unpack r H i‖) :=
    Wiener.mem_coeff (Wiener.weight_pos r) H.val
  rw [Jet.unpack_norm r,Wiener.size,← tsum_mul_left]
  apply ((force_of_proj r hp).1 _).summable.tsum_le_tsum _ (hu.mul_left _)
  intro i
  unfold mass
  by_cases hi : Jet.unpack r H i = 0
  · simp [hi]
  have hj := (Wiener.mem_indices L i).mp (by by_contra hn; exact hi (he i hn))
  have hv : |(i:ℝ)| ≤ L := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast hj
  have hw : weight (2/L) i ≤ Real.exp (4*Real.pi) := by
    apply Real.exp_le_exp.mpr
    apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*Real.pi*(2/(L:ℝ)))).trans
    apply le_of_eq
    field_simp
    norm_num
  rw [← mul_assoc,mul_assoc _ D]
  exact mul_le_mul_of_nonneg_right
    (hw.trans (le_mul_of_one_le_right (Real.exp_pos _).le (h i hi))) (norm_nonneg _)

theorem cosine_source (r : ℝ) (hL : 0 < L) (z : ℂ) (hz : ‖z‖ = 1) :
    size (2/L) (Jet.unpack r (cosine L z hz)) ≤ Real.exp (4*Real.pi) * (L:ℝ)^(-r) := by
  have hm : (1:ℝ) ≤ L := Nat.one_le_cast.mpr hL
  have hp (i : ℤ) (hi : Jet.unpack r (cosine L z hz) i ≠ 0) :
      1 ≤ (L:ℝ)^(-r) * Wiener.weight r i := by
    have he : |(i:ℝ)| = L := by
      rw [cosine_unpack r hL] at hi
      split at hi
      · rename_i he; simp [he]
      split at hi
      · rename_i he; simp [he]
      exact False.elim (hi rfl)
    rw [Wiener.weight,he,max_eq_right hm,Real.rpow_neg (by positivity),
      inv_mul_cancel₀ (by positivity)]
  simpa [cosine_norm hL z hz] using finite_source hL (cosine_proj hL z hz) hp

theorem column_bounded (h : Shell.Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (L : ℕ) (hL : 0 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ f H : X, ‖f‖ ≤ Shell.small τ C r →
      proj L f = f → proj L H = H → ‖column ω r s f H‖ ≤ B * ‖H‖ := by
  have hr : 0 ≤ r := by linarith [h.smooth,h.tau]
  let σ := (1/128:ℝ)/L
  have hσ : 0 < σ := by unfold σ; positivity
  have hj := scale_pos (τ := τ) h.positive hσ
  have hc := Shell.conversion_pos hs
  refine ⟨Shell.conversion s * (4*(L:ℝ))^s *
    (120*(scale τ C σ)^2 * (Real.exp (4*Real.pi)*1)),by positivity,?_⟩
  intro f H hf hp hH
  obtain ⟨hv,hv'⟩ := column_each h hw hs hL hf hp hH (h.bounds σ hσ)
  have he := finite_source (r := r) (D := 1) hL hH
    (fun i _ => by rw [one_mul]; exact Wiener.weight_ge_one hr i)
  rw [mul_assoc (Shell.conversion s * _),mul_assoc (120*_)]
  exact (axis_weight hs hL hv).trans (mul_le_mul_of_nonneg_left
    (hv'.trans (mul_le_mul_of_nonneg_left he (by positivity))) (by positivity))

end KAM.II
