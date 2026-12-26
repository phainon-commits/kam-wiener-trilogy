import KAM.III.ProfileVariationScore

/-! Sharp frequency support at every finite maximizer. -/
noncomputable section
namespace KAM.III.Profile

theorem optimizer_degree {T : ℝ} (hT : 0 < T) (b : ℤ) (p : Phase)
    (hmax : C T = objective T b p) (j : ℤ) (hj : p.seq j ≠ 0) :
    |(j:ℝ)|^s ≤ offPeakL2*(T-2*Real.pi*p.cost)/(2*Real.pi*Real.sqrt 2*B b p) := by
  have hobj : W ≤ objective T b p := hmax ▸ W_le_C hT.le
  have hB : W ≤ B b p := hobj.trans ((mul_le_mul_of_nonneg_right
    (penalty_le_one hT p.cost_nonneg) (B_nonneg _ _)).trans_eq (one_mul _))
  have hBp : 0 < B b p := ((by norm_num : (0:ℝ) < 6.85).trans_le peak_lower).trans_le hB
  have hj₀ : j ≠ 0 := by intro h; exact hj (h ▸ p.mean_zero)
  have hnorm : 1 ≤ |(j:ℝ)| := by
    have hpos : 0 < |j| := abs_pos.mpr hj₀
    have h : (1:ℤ) ≤ |j| := by omega
    exact_mod_cast h
  let F := KAM.I.Wiener.weight s j
  let D := Real.sqrt 2*‖p.seq j‖
  have hD : 0 < D := mul_pos (Real.sqrt_pos.2 (by norm_num)) (norm_pos_iff.mpr hj)
  have hFD : 0 ≤ Real.sqrt 2*F*D := by positivity [KAM.I.Wiener.weight_pos s j]
  have hpair : F*pairSize p j = Real.sqrt 2*F*D := by
    rw [pairSize_two hj₀]
    dsimp only [D]
    calc
      F*(2*‖p.seq j‖) = (Real.sqrt 2)^2*(F*‖p.seq j‖) := by
        rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        ring
      _ = Real.sqrt 2*F*(Real.sqrt 2*‖p.seq j‖) := by ring
  have hcap := feasible_cap hT b p hobj
  have hpen (v : Phase) (hvc : v.cost ≤ cap T) :
      penalty T v.cost = 1-2*Real.pi*v.cost/T := by
    have h := (le_div_iff₀ (show 0 < 2*Real.pi by positivity)).1 hvc
    unfold penalty
    rw [max_eq_left (sub_nonneg.mpr ((div_le_one₀ hT).2 (by linarith)))]
  have h : F ≤ offPeakL2*(T-2*Real.pi*p.cost)/(2*Real.pi*Real.sqrt 2*B b p) := by
    refine frequency_bound (M:=mass*D^2/2) hT hBp hD (by norm_num : (0:ℝ) < 1) ?_
    intro t ht ht'
    let q := shrinkPair p j t ht.le ht'.le
    have hcost : q.cost = p.cost-t*(Real.sqrt 2*F*D) := by
      rw [show q.cost = _ from shrinkPair_cost p j ht.le ht'.le,hpair]
    have hq : q.cost ≤ cap T := by
      rw [hcost]
      exact (sub_le_self _ (mul_nonneg ht.le hFD)).trans hcap
    have hscore := shrinkPair_lower_score p b hj hB ht.le ht'.le
    change _ ≤ B b q at hscore
    have hle := mul_le_mul_of_nonneg_left hscore (penalty_nonneg T q.cost)
    rw [hpen q hq,hcost] at hle
    have hopt := objective_le hT b q
    rw [hmax,objective,objective,hpen q hq,hpen p hcap,hcost] at hopt
    exact hle.trans hopt
  simpa only [F,KAM.I.Wiener.weight,max_eq_right hnorm] using h

end KAM.III.Profile
