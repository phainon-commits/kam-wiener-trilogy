import KAM.Supplement.BandStationary
import KAM.Supplement.SlopeCarrier

/-! Simultaneous mass bound for the true background carrier. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III

def bandMassError (P : ℕ) (δ M : ℝ) : ℝ :=
  M/(δ^2) + (δ^2+M)*(16*Profile.mass)/(2*Real.pi*P)^2

theorem band_carrier_mass {u : Strip.Seq} (hu : Mem 0 u) (hr : RealSeq u)
    (hd : Mem 0 (D u)) (hdd : Mem 0 (D (D u))) {P : ℕ} (hP : 0 < P)
    (Q L : ℕ) {δ M : ℝ} (hδ : 0 < δ)
    (hM : 2*Real.pi*L*size 0 (D (D u)) ≤ M) (V : Finset ℤ) :
    ∑ j ∈ V, ‖carrier (L:ℤ) u ((Q:ℤ)+j*(P:ℤ))‖ ≤ 1+bandMassError P δ M := by
  let k j := (Q:ℤ)+j*(P:ℤ)
  let s (x : ℝ) := 2*Real.pi*((L:ℝ)*(1+(eval (D u) (x:ℂ)).re)-(Q:ℝ))
  let s' (x : ℝ) := 2*Real.pi*(L:ℝ)*(eval (D (D u)) (x:ℂ)).re
  let d : ℝ := 2*Real.pi*P
  let z (j : ℤ) (x : ℝ) := s x-d*(j:ℝ)
  have hd' : 0 < d := by dsimp [d]; positivity
  have hM0 : 0 ≤ M := (mul_nonneg (by positivity) (size_nonneg _ _)).trans hM
  have hDer (x : ℝ) : HasDerivAt s (s' x) x := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (Shell.deriv_at_axis hd hdd x)
    have hh := ((((h.const_add 1).const_mul (L:ℝ)).sub_const (Q:ℝ)).const_mul (2*Real.pi))
    simpa only [s,s',mul_assoc,Complex.reCLM_apply,Function.comp_apply] using hh
  have hds : Continuous s' := continuous_const.mul (Complex.continuous_re.comp (hdd.continuous_eval le_rfl))
  have hsp : s 1=s 0 := by
    simpa only [s,Complex.ofReal_one,Complex.ofReal_zero,zero_add] using
      congrArg (fun w : ℂ => 2*Real.pi*((L:ℝ)*(1+w.re)-Q)) (eval_periodic (D u) 0)
  have hSz (x : ℝ) : |s' x| ≤ M := by
    dsimp [s']
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*L)]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      (hdd.eval_bound (by simp))) (by positivity)).trans hM
  have hz (j : ℤ) (x : ℝ) : HasDerivAt (z j) (s' x) x := (hDer x).sub_const _
  have hF (j : ℤ) (x : ℝ) : HasDerivAt (carrierRow u L (k j))
      (Complex.I*(z j x:ℂ)*carrierRow u L (k j) x) x := by
    have he : carrierSlope u L (k j) x = Complex.I*(z j x:ℂ) := by
      rw [carrierSlope,← hr.differentiated.eval_real x]
      simp only [mode,k,z,s,d]
      push_cast
      ring
    rw [← he,mul_comm (carrierSlope u L (k j) x)]; exact carrierRow_deriv hu hd _ x
  have hRow (j : ℤ) : ‖carrier (L:ℤ) u (k j)‖ ≤
      ∫ x in (0:ℝ)..1, (δ^2+M)/bandDenominator δ (z j x) := by
    rw [← carrierRow_integral hu]
    exact band_stationary_row hδ (hz j) hds (by simp only [z,hsp]) (hF j)
      (carrierRow_period u L _) (carrierRow_unit hu hr _) hSz
  have hc (j : ℤ) : Continuous (fun x => (δ^2+M)/bandDenominator δ (z j x)) :=
    continuous_const.div (continuous_const.add
      ((continuous_iff_continuousAt.mpr fun x => (hz j x).continuousAt).pow 2))
      (fun x => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg (z j x))))
  have hSum := Finset.sum_le_sum (s := V) (fun j _ => hRow j)
  rw [← intervalIntegral.integral_finsetSum (fun j _ => (hc j).intervalIntegrable _ _)] at hSum
  refine hSum.trans ?_
  have hPt (x : ℝ) : (∑ j ∈ V, (δ^2+M)/bandDenominator δ (z j x)) ≤
      (δ^2+M)*((δ^2)⁻¹+(16*Profile.mass)/d^2) := by
    simp only [z,div_eq_mul_inv,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (band_stationary_denominator hδ hd' (s x) V)
      (add_nonneg (sq_nonneg _) hM0)
  have hIntegrable := (continuous_finsetSum V (fun j _ => hc j)).intervalIntegrable
    (μ := MeasureTheory.volume) (0:ℝ) 1
  refine (intervalIntegral.integral_mono_on zero_le_one hIntegrable intervalIntegrable_const
    (fun x _ => hPt x)).trans_eq ?_
  rw [intervalIntegral.integral_const,sub_zero,one_smul]
  dsimp [bandMassError,d]
  field_simp [hδ.ne',Real.pi_ne_zero,show (P:ℝ) ≠ 0 by positivity]
  ring

end KAM.Supplement
