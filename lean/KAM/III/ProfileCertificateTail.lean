import KAM.III.ProfileCertificateBounds

/-! Midpoint tail bounds used for the positive rational weight sums. -/
noncomputable section
namespace KAM.III.Profile.Certificate

theorem midpoint_rpow_two {x : ℝ} (hx : 1/2 < x) :
    (x^2)⁻¹ ≤ (x-1/2)⁻¹-(x+1/2)⁻¹ := by
  have hl : 0 < x-1/2 := sub_pos.mpr hx
  have hu : 0 < x+1/2 := by linarith
  have hh : (x-1/2)⁻¹-(x+1/2)⁻¹ = ((x-1/2)*(x+1/2))⁻¹ := by
    rw [inv_eq_one_div,inv_eq_one_div,div_sub_div (1:ℝ) 1 hl.ne' hu.ne',inv_eq_one_div]
    congr 1
    ring
  rw [hh]
  exact inv_anti₀ (mul_pos hl hu) (by nlinarith)

theorem midpoint_rpow_four {x : ℝ} (hx : 1/2 < x) :
    (x^4)⁻¹ ≤ (3*(x-1/2)^3)⁻¹-(3*(x+1/2)^3)⁻¹ := by
  have hl : 0 < x-1/2 := sub_pos.mpr hx
  have hu : 0 < x+1/2 := by linarith
  have hz : 0 < x := by linarith
  let d := (x-1/2)*(x+1/2)
  have hd : 0 < d := mul_pos hl hu
  have he : (3*(x-1/2)^3)⁻¹-(3*(x+1/2)^3)⁻¹ = (x^2+1/12)/(d^3) := by
    have h₁ : (3*(x-1/2)^3) ≠ 0 := by positivity
    have h₂ : (3*(x+1/2)^3) ≠ 0 := by positivity
    rw [inv_eq_one_div,inv_eq_one_div,div_sub_div (1:ℝ) 1 h₁ h₂]
    have hn : 1*(3*(x+1/2)^3)-(3*(x-1/2)^3)*1 = 9*(x^2+1/12) := by ring
    have hden : (3*(x-1/2)^3)*(3*(x+1/2)^3) = 9*d^3 := by unfold d; ring
    rw [hn,hden,mul_div_mul_left _ _ (by norm_num : (9:ℝ) ≠ 0)]
  rw [he]
  calc
    _ = x^2/(x^2)^3 := by field_simp [hz.ne']
    _ ≤ x^2/d^3 := div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hd _)
      (pow_le_pow_left₀ hd.le (by unfold d; nlinarith) 3)
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem tail_of_telescope (f g : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (h : ∀ n, f n ≤ (g n-g (n+1))) : (∑' n, f n) ≤ g 0 := by
  apply Real.tsum_le_of_sum_range_le hf
  intro N
  have hN : (∑ n ∈ Finset.range N, (g n-g (n+1))) = g 0-g N := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  exact ((Finset.sum_le_sum (s:=Finset.range N) (fun n _ => h n)).trans_eq hN).trans
    (sub_le_self _ (hg N))

end KAM.III.Profile.Certificate



