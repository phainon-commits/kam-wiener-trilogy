import KAM.III.ProfileQuadraticError

/-! The first nonzero term immediately above the critical budget. -/
noncomputable section
namespace KAM.III.Profile

theorem onset_pos : 0 < onset :=
  div_pos (mul_pos (by positivity) ((by norm_num : (0:ℝ) < 6.85).trans_le peak_lower))
    initialSlope_pos

theorem onset_lt_forty : onset < 40 := by
  have hW : W < 7 := by
    have hd : (0.381:ℝ) ≤ 1-golden := by linarith only [golden_tight.2]
    have hq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.381) hd 2
    unfold W w
    norm_num only [Int.cast_one]
    exact (inv_anti₀ (by norm_num : (0.381:ℝ)^2 > 0) hq).trans_lt (by norm_num)
  have hu₁ := mul_lt_mul_of_pos_left hW Real.pi_pos
  have hu₂ := mul_lt_mul_of_pos_right Real.pi_lt_four (by norm_num : (0:ℝ) < 7)
  unfold onset
  exact (div_lt_iff₀ initialSlope_pos).2 (by linarith only [hu₁,hu₂,initialSlope_lower])

theorem cosine_first (z : ℝ) : FirstHarmonic (cosinePhase z) := by
  intro j h₁ h₂
  simp [cosinePhase,cosineSeq,h₁,h₂]

theorem onset_quadratic :
    ∃ δ > 0, ∃ M ≥ 0, ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
      |C (onset*(1+ε)) - (W+(initialSlope^2/(4*onsetCurvature))*ε^2)| ≤ M*ε^3 := by
  let k := onsetRate
  let a := initialSlope/(2*onsetCurvature)
  let R := k⁻¹+a
  let δ := min R⁻¹ (min (k*R)⁻¹ (40/onset-1))
  have hk : 0 < k := onsetRate_pos
  have hD := onset_curvature_pos
  have ha : 0 < a := by have := initialSlope_pos; dsimp [a]; positivity
  have hR : 0 < R := by unfold R; positivity
  have hδ : 0 < δ := by
    unfold δ
    apply lt_min (by positivity)
    apply lt_min (by positivity)
    exact sub_pos.mpr ((one_lt_div₀ onset_pos).2 onset_lt_forty)
  refine ⟨δ,hδ,onsetError R,onset_error_nonneg hR.le,?_⟩
  intro ε he hε
  let T := onset*(1+ε)
  have hT : 0 < T := by have := onset_pos; dsimp [T]; positivity
  have hpos : 0 < 1+ε := by linarith
  have hev : ε ≤ 40/onset-1 :=
    hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hT' : T ≤ 40 := by
    have h := (le_div_iff₀ onset_pos).1 (show 1+ε ≤ 40/onset by linarith only [hev])
    simpa [T,mul_comm] using h
  have hlow (p : Phase) (hp : p.cost ≤ R*ε) : p.cost ≤ 1 := by
    have h' : ε ≤ R⁻¹ := hε.trans (min_le_left _ _)
    have h := mul_le_mul_of_nonneg_left h' hR.le
    rw [mul_inv_cancel₀ hR.ne'] at h
    exact hp.trans h
  have hpen (p : Phase) (hp : p.cost ≤ R*ε) : k*p.cost/(1+ε) ≤ 1 := by
    have h' : ε ≤ (k*R)⁻¹ := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h := mul_le_mul_of_nonneg_left h' (mul_nonneg hk.le hR.le)
    rw [mul_inv_cancel₀ (mul_ne_zero hk.ne' hR.ne')] at h
    have h'' := mul_le_mul_of_nonneg_left hp hk.le
    apply (div_le_one₀ hpos).2
    nlinarith only [h,h'',he]
  have hcast (p : Phase) : 2*Real.pi*p.cost/T = k*p.cost/(1+ε) := by
    rw [← div_mul_eq_mul_div,show 2*Real.pi/T = k/(1+ε) from onset_rate_identity he]
    ring
  have hupper : C T ≤ W+(initialSlope^2/(4*onsetCurvature))*ε^2+onsetError R*ε^3 := by
    obtain ⟨b,p,_,_,hmax⟩ := profile_attained hT
    obtain ⟨rfl,hsmall,hvan⟩ := small_budget_harmonics hT hT' b p hmax
    have hb : W ≤ objective T 1 p := hmax ▸ W_le_C hT.le
    have hcap := feasible_cap hT 1 p hb
    have hratio : k*p.cost/(1+ε) ≤ 1 := by
      rw [← hcast p]
      apply (div_le_one₀ hT).2
      have h := (le_div_iff₀ (show (0:ℝ) < 2*Real.pi by positivity)).1 hcap
      simpa [mul_comm] using h
    have heq : objective T 1 p = (1-k*p.cost/(1+ε))*B 1 p := by
      rw [objective,penalty,hcast,max_eq_left (sub_nonneg.mpr hratio)]
    have hlin := mul_le_mul_of_nonneg_left (B_one_tangent p hsmall.le) (sub_nonneg.mpr hratio)
    have hz := onset_amplitude_bound he p.cost_nonneg ((heq ▸ hb).trans hlin)
    have hR₁ : k⁻¹ ≤ R := le_add_of_nonneg_right ha.le
    have hzR : p.cost ≤ R*ε :=
      (hz.trans_eq (div_eq_inv_mul _ _)).trans (mul_le_mul_of_nonneg_right hR₁ he)
    have herror := (abs_le.mp (objective_quadratic_error he (first_harmonic_of_vanish hvan)
      (hlow p hzR) hzR (hpen p hzR))).2
    have hQ := quadratic_complete_square ε p.cost
    have hQ' : 0 ≤ onsetCurvature*(p.cost-a*ε)^2 := by positivity
    rw [hmax]
    change objective T 1 p ≤ _
    change objective T 1 p-(W+initialSlope*ε*p.cost-onsetCurvature*p.cost^2) ≤ _ at herror
    change _ = _ - onsetCurvature*(p.cost-a*ε)^2 at hQ
    linarith only [herror,hQ,hQ']
  have hlower : W+(initialSlope^2/(4*onsetCurvature))*ε^2-onsetError R*ε^3 ≤ C T := by
    let p := cosinePhase (a*ε)
    have hcost : p.cost = a*ε := by unfold p; rw [cosine_cost,abs_of_nonneg (by positivity)]
    have hR₂ : a ≤ R := le_add_of_nonneg_left (inv_pos.mpr hk).le
    have hscale : p.cost ≤ R*ε := hcost ▸ mul_le_mul_of_nonneg_right hR₂ he
    have herror := (abs_le.mp (objective_quadratic_error he (cosine_first _) (hlow p hscale)
      hscale (hpen p hscale))).1
    have hshape : W+initialSlope*ε*p.cost-onsetCurvature*p.cost^2 =
        W+(initialSlope^2/(4*onsetCurvature))*ε^2 := by
      rw [hcost,quadratic_complete_square]
      change _ - onsetCurvature*(a*ε-a*ε)^2 = _
      rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero]
    have hp := objective_le hT 1 p
    change -(onsetError R*ε^3) ≤ objective T 1 p-
      (W+initialSlope*ε*p.cost-onsetCurvature*p.cost^2) at herror
    rw [hshape] at herror
    linarith only [herror,hp]
  exact abs_le.mpr ⟨by linarith only [hlower],by linarith only [hupper]⟩

end KAM.III.Profile

