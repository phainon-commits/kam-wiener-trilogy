import KAM.Supplement.BandVariation
import KAM.Supplement.BandStationaryMass
import KAM.Supplement.BandTrigRoots

/-! Finite row mass of a trigonometric background. This bound uses the
number of zeros of its curvature instead of the size of the curvature. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III MeasureTheory Set

theorem band_finite_row_mass {s s' : ℝ → ℝ} (F : ℤ → ℝ → ℂ) (T : Finset ℝ)
    {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) (V : Finset ℤ)
    (hs : ∀ x, HasDerivAt s (s' x) x) (hs' : Continuous s') (hsp : s 1=s 0)
    (hzero : (∀ x : ℝ, s' x=0) ∨ ∀ x ∈ Ioo (0:ℝ) 1, s' x=0 → x∈T)
    (hF : ∀ j x, HasDerivAt (F j) (Complex.I*((s x-D*(j:ℝ):ℝ):ℂ)*F j x) x)
    (hFp : ∀ j, F j 1=F j 0) (hFu : ∀ j x, ‖F j x‖=1) :
    (∑ j ∈ V, ‖∫ x in (0:ℝ)..1, F j x‖) ≤
      1+δ^2*(16*Profile.mass)/D^2+V.card*((T.card:ℝ)+1)*(Real.pi/δ) := by
  let z (j : ℤ) (x : ℝ) := s x-D*(j:ℝ)
  let q j x := δ^2/bandDenominator δ (z j x)
  let v j x := |s' x|/bandDenominator δ (z j x)
  have hD0 (j : ℤ) (x : ℝ) : 0 < bandDenominator δ (z j x) := by unfold bandDenominator; positivity
  have hz (j : ℤ) (x : ℝ) : HasDerivAt (z j) (s' x) x := (hs x).sub_const _
  have hzc (j : ℤ) : Continuous (z j) := continuous_iff_continuousAt.mpr (fun x => (hz j x).continuousAt)
  have hdc (j : ℤ) : Continuous (fun x => bandDenominator δ (z j x)) :=
    continuous_const.add ((hzc j).pow 2)
  have hqc (j : ℤ) : Continuous (q j) := continuous_const.div (hdc j) (fun x => (hD0 j x).ne')
  have hvc (j : ℤ) : Continuous (v j) := hs'.abs.div (hdc j) (fun x => (hD0 j x).ne')
  have hRow (j : ℤ) : ‖∫ x in (0:ℝ)..1, F j x‖ ≤
      (∫ x in (0:ℝ)..1, q j x)+(∫ x in (0:ℝ)..1, v j x) := by
    have h := band_stationary_row_function hδ (hz j) hs' (by simp only [z,hsp]) (hF j)
      (hFp j) (hFu j) hs'.abs (fun _ => le_rfl)
    rw [← intervalIntegral.integral_add ((hqc j).intervalIntegrable _ _) ((hvc j).intervalIntegrable _ _)]
    simpa only [q,v,add_div] using h
  have hV (j : ℤ) : (∫ x in (0:ℝ)..1, v j x) ≤ (T.card+1:ℝ)*(Real.pi/δ) := by
    rcases hzero with h|h
    · simp only [v,h,abs_zero,zero_div,intervalIntegral.integral_zero]
      positivity
    · exact band_variation_cost (hz j) hs' hδ T zero_le_one h
  have hQ₁ (x : ℝ) : (∑ j ∈ V, q j x) ≤ 1+δ^2*(16*Profile.mass)/D^2 := by
    simp only [q,div_eq_mul_inv,← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left (band_stationary_denominator hδ hD (s x) V) (sq_nonneg δ)
    exact h.trans_eq (by
      rw [mul_add,mul_inv_cancel₀ (by positivity : δ^2 ≠ 0)]
      ring)
  have hQ : (∑ j ∈ V, ∫ x in (0:ℝ)..1, q j x) ≤ 1+δ^2*(16*Profile.mass)/D^2 := by
    rw [← intervalIntegral.integral_finsetSum (fun j _ => (hqc j).intervalIntegrable _ _)]
    have hInt := (continuous_finsetSum V (fun j _ => hqc j)).intervalIntegrable
      (μ := volume) (0:ℝ) 1
    exact (intervalIntegral.integral_mono_on zero_le_one hInt intervalIntegrable_const
      (fun x _ => hQ₁ x)).trans_eq (by rw [intervalIntegral.integral_const,sub_zero,one_smul])
  have hBound := Finset.sum_le_sum (s := V) (fun j _ => hRow j)
  rw [Finset.sum_add_distrib] at hBound
  refine hBound.trans (add_le_add hQ ?_)
  refine (Finset.sum_le_sum (fun j _ => hV j)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

theorem band_trig_carrier_mass {u : Strip.Seq} (hu : Mem 0 u) (hr : RealSeq u)
    (hd : Mem 0 (D u)) (hdd : Mem 0 (D (D u))) {M P : ℕ}
    (hBand : bandCut M (D (D u)) = D (D u)) (hP : 0 < P) (Q : ℕ) {L : ℕ} (hL : 0 < L)
    {δ : ℝ} (hδ : 0 < δ) (V : Finset ℤ) :
    (∑ j ∈ V, ‖carrier (L:ℤ) u ((Q:ℤ)+j*(P:ℤ))‖) ≤
      1+δ^2*(16*Profile.mass)/(2*Real.pi*P)^2+V.card*(2*(M:ℝ)+1)*(Real.pi/δ) := by
  let k j := (Q:ℤ)+j*(P:ℤ)
  let s (x : ℝ) := 2*Real.pi*((L:ℝ)*(1+(eval (D u) (x:ℂ)).re)-(Q:ℝ))
  let s' (x : ℝ) := 2*Real.pi*(L:ℝ)*(eval (D (D u)) (x:ℂ)).re
  let d : ℝ := 2*Real.pi*P
  let F (j : ℤ) := carrierRow u L (k j)
  have hd' : 0 < d := by dsimp [d]; positivity
  have hDer (x : ℝ) : HasDerivAt s (s' x) x := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (Shell.deriv_at_axis hd hdd x)
    have hh := ((((h.const_add 1).const_mul (L:ℝ)).sub_const (Q:ℝ)).const_mul (2*Real.pi))
    simpa only [s,s',mul_assoc,Complex.reCLM_apply,Function.comp_apply] using hh
  have hds : Continuous s' := continuous_const.mul (Complex.continuous_re.comp (hdd.continuous_eval le_rfl))
  have hsp : s 1=s 0 := by
    simpa only [s,Complex.ofReal_one,Complex.ofReal_zero,zero_add] using
      congrArg (fun z : ℂ => 2*Real.pi*((L:ℝ)*(1+z.re)-Q)) (eval_periodic (D u) 0)
  have hF (j : ℤ) (x : ℝ) : HasDerivAt (F j)
      (Complex.I*((s x-d*(j:ℝ):ℝ):ℂ)*F j x) x := by
    have he : carrierSlope u L (k j) x = Complex.I*((s x-d*(j:ℝ):ℝ):ℂ) := by
      rw [carrierSlope,← hr.differentiated.eval_real x]
      simp only [mode,k,s,d]
      push_cast
      ring
    rw [← he,mul_comm (carrierSlope u L (k j) x)]; exact carrierRow_deriv hu hd _ x
  have hRow (j : ℤ) : (∫ x in (0:ℝ)..1, F j x) = carrier (L:ℤ) u (k j) := carrierRow_integral hu _
  obtain ⟨T,hT,hzero⟩ : ∃ T : Finset ℝ, T.card ≤ 2*M ∧
      ((∀ x : ℝ, s' x=0) ∨ ∀ x ∈ Ioo (0:ℝ) 1, s' x=0 → x∈T) := by
    rcases bandTrigRoots M (D (D u)) with h|⟨T,hT,hroot⟩
    · simp_rw [hBand] at h
      exact ⟨∅,by simp,Or.inl (fun x => by simp only [s',h,Complex.zero_re,mul_zero])⟩
    · refine ⟨T,hT,Or.inr (fun x hx h => ?_)⟩
      apply hroot x hx
      rw [hBand,← hr.differentiated.differentiated.eval_real x]
      have hC : 2*Real.pi*(L:ℝ) ≠ 0 := by positivity
      exact_mod_cast ((mul_eq_zero.mp h).resolve_left hC)
  have h := band_finite_row_mass F T hd' hδ V hDer hds hsp hzero hF
    (fun j => carrierRow_period u L (k j)) (fun j => carrierRow_unit hu hr (k j))
  simp_rw [hRow] at h
  have hc : (T.card:ℝ) ≤ 2*(M:ℝ) := by exact_mod_cast hT
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hc le_rfl) (by positivity)) (by positivity)))

end KAM.Supplement
