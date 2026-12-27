import KAM.Supplement.BandPhaseSize
import KAM.Supplement.BandCell
import KAM.Supplement.SparseOsc

/-! Phase suppression is uniform over each cell's quadratic coefficients
and over each chosen Fourier row. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet KAM.III KAM.III.Profile Filter Set MeasureTheory
open scoped Topology

theorem band_large_quadratic (d : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ p : Phase, degree d p → K≤p.cost →
      ∀ a b c k : ℝ, 1/(4*Real.pi)≤k →
      ‖∫ x in (0:ℝ)..1, waveR (a+b*x+c*x^2+k*p.val x)‖ ≤ ε := by
  have hLoss := (logLoss_zero d).eventually (gt_mem_nhds (show 0<ε/3 by positivity))
  have hηsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, η<1 := (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  have hηpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0<η := self_mem_nhdsWithin
  obtain ⟨η,hη⟩ := (hLoss.and (hηsmall.and hηpos)).exists
  have hη₀ : 0<η := hη.2.2
  have hη₁ : η<1 := hη.2.1
  let C := 2*(Real.pi+(2+Real.pi)/‖mode 1‖)
  let A := 4*(d:ℝ)+1
  let μ := 3*A*C/ε
  let Λ := 6*A*μ^2/ε
  let K := 4*Real.pi*Λ*bandPhaseWeight d/η
  have hA : 0<A := by dsimp [A]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  have hμ : 0<μ := by dsimp [μ]; positivity
  have hΛ : 0<Λ := by dsimp [Λ]; positivity
  have hK : 0<K := by dsimp [K]; positivity [band_phaseWeight_pos d]
  refine ⟨K,hK,?_⟩
  intro p hp hcp a b c k hk
  let R := ∑' i : ℤ, ‖bandDerivative 3 p.seq i‖
  let u := normalizeSlope R (bandDerivative 3 p.seq)
  obtain ⟨hR,hu⟩ := band_normalized_third hp (hK.trans_le hcp)
  let φ (x : ℝ) := a+b*x+c*x^2+k*p.val x
  let p₁ (x : ℝ) := b+2*c*x+k*(eval (bandDerivative 1 p.seq) (x:ℂ)).re
  let p₂ (x : ℝ) := 2*c+k*(eval (bandDerivative 2 p.seq) (x:ℂ)).re
  let p₃ (x : ℝ) := k*(eval (bandDerivative 3 p.seq) (x:ℂ)).re
  have hφ (x : ℝ) : HasDerivAt φ (p₁ x) x := by
    have h := (((hasDerivAt_id x).const_mul b).const_add a).add
      (((hasDerivAt_id x).pow 2).const_mul c)
    have he : bandDerivative 1 p.seq = derivSeq p := by
      funext i; simp only [bandDerivative,derivSeq,Coeff.diagonal_apply,pow_one]
    convert h.add ((phase_deriv p x).const_mul k) using 1
    all_goals try rfl
    all_goals try simp only [p₁,he,valD,id_eq]
    all_goals ring
  have hp₁ (x : ℝ) : HasDerivAt p₁ (p₂ x) x := by
    have h := ((((hasDerivAt_id x).const_mul (2*c)).const_add b).add
      ((band_phase_real_deriv hp 1 x).const_mul k))
    change HasDerivAt ((fun t => b+2*c*t)+
      fun t : ℝ => k*(eval (bandDerivative 1 p.seq) (t:ℂ)).re) (p₂ x) x
    simpa only [p₂,id_eq,mul_one] using h
  have hp₂ (x : ℝ) : HasDerivAt p₂ (p₃ x) x :=
    ((band_phase_real_deriv hp 2 x).const_mul k).const_add _
  have hAmp : Λ ≤ k*R*η := by
    have hWR : K≤bandPhaseWeight d*R := hcp.trans (band_phase_cost_lower hp)
    have hΛR : 4*Real.pi*Λ≤R*η := by
      have h' := (div_le_iff₀ hη₀).mp hWR
      exact le_of_mul_le_mul_left (show bandPhaseWeight d*(4*Real.pi*Λ) ≤ bandPhaseWeight d*(R*η) by
        nlinarith only [h']) (band_phaseWeight_pos d)
    have h₁ : Λ≤R*η/(4*Real.pi) := (le_div_iff₀ (show 0<4*Real.pi by positivity)).mpr (by
      rw [mul_comm Λ]
      exact hΛR)
    have h₂ := mul_le_mul_of_nonneg_right hk (show 0≤R*η by positivity)
    rw [one_div,← div_eq_inv_mul] at h₂
    exact h₁.trans (h₂.trans_eq (by ring))
  have hEq (x : ℝ) : p₃ x=k*R*(eval u (x:ℂ)).re := by
    have h := congrArg Complex.re (normalize_eval hR (bandDerivative 3 p.seq) x)
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
    dsimp [p₃]
    rw [← h,mul_assoc]
  have hk₀ : 0 ≤ k := (show 0≤1/(4*Real.pi) by positivity).trans hk
  have hkR : 0≤k*R := mul_nonneg hk₀ hR.le
  have h := band_osc_finite hu hη₀ hη₁ hΛ hμ hφ hp₁ hp₂
    (fun x _ hx => hAmp.trans (by rw [hEq]; exact mul_le_mul_of_nonneg_left hx hkR))
    (fun x _ hx => by
      rw [hEq]
      exact (mul_le_mul_of_nonneg_left hx hkR).trans (by linarith only [hAmp]))
  refine h.trans ?_
  have hμe : A*(C/μ)=ε/3 := by
    dsimp [μ]
    field_simp [hA.ne',hC.ne',hε.ne']
    try ring
  have hΛe : A*(2*μ^2/Λ)=ε/3 := by
    dsimp only [Λ]
    field_simp [hA.ne',hμ.ne',hε.ne']
    try ring
  change A*(C/μ+2*μ^2/Λ)+logLoss d η≤ε
  linarith only [hμe,hΛe,hη.1]

end KAM.Supplement
