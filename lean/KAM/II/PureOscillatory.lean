import KAM.II.PureReverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace KAM.II.Pure
open I I.Strip MeasureTheory Set

def reg (μ x : ℝ) : ℝ := x/(x^2+μ^2)

def regD (μ x : ℝ) : ℝ := (μ^2-x^2)/(x^2+μ^2)^2

theorem reg_deriv (μ x : ℝ) (hμ : 0 < μ) : HasDerivAt (reg μ) (regD μ x) x := by
  have h : x^2+μ^2 ≠ 0 := by positivity
  unfold reg regD
  convert (hasDerivAt_id x).div (((hasDerivAt_id x).pow 2).add_const (μ^2)) h using 1
  all_goals try rfl
  all_goals simp only [Pi.pow_apply,id_eq]
  ring

theorem reg_bound (μ x : ℝ) (hμ : 0 < μ) : |reg μ x| ≤ 1/μ := by
  have h : 0 < x^2+μ^2 := by positivity
  rw [reg,abs_div,abs_of_pos h,div_le_div_iff₀ h hμ, one_mul]
  rw [← sq_abs x]
  nlinarith [sq_nonneg (|x|-μ),sq_nonneg |x|,sq_nonneg μ]

theorem regD_bound (μ x : ℝ) (hμ : 0 < μ) : |regD μ x| ≤ 1/(x^2+μ^2) := by
  have h : 0 < x^2+μ^2 := by positivity
  rw [regD,abs_div,abs_of_nonneg (sq_nonneg (x^2+μ^2))]
  apply (div_le_iff₀ (sq_pos_of_pos h)).2
  rw [show 1/(x^2+μ^2)*(x^2+μ^2)^2 = x^2+μ^2 by field_simp [h.ne']]
  exact abs_le.mpr ⟨by linarith [sq_nonneg μ],by linarith [sq_nonneg x]⟩

theorem arctan_primitive {p dp : ℝ → ℝ} (hp : ∀ x, HasDerivAt p (dp x) x)
    (μ : ℝ) (hμ : 0 < μ) (a b : ℝ) (hpc : Continuous dp) :
    (∫ x in a..b, dp x/(p x^2+μ^2)) ≤ Real.pi/μ := by
  have hcont : Continuous p := continuous_iff_continuousAt.mpr (fun x => (hp x).continuousAt)
  have hD : Continuous (fun x => dp x/(p x^2+μ^2)) :=
    hpc.div ((hcont.pow 2).add continuous_const) (fun x => by positivity)
  let G : ℝ → ℝ := fun x => Real.arctan (p x/μ)/μ
  have hG (x : ℝ) : HasDerivAt G (dp x/(p x^2+μ^2)) x := by
    unfold G
    convert (((Real.hasDerivAt_arctan (p x/μ)).comp x ((hp x).div_const μ)).div_const μ) using 1
    all_goals try rfl
    all_goals field_simp [hμ.ne', show p x ^ 2 + μ^2 ≠ 0 by positivity]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hG x) (hD.intervalIntegrable _ _)]
  unfold G
  rw [← sub_div,div_le_div_iff_of_pos_right hμ]
  linarith [Real.arctan_lt_pi_div_two (p b/μ),Real.neg_pi_div_two_lt_arctan (p a/μ)]

/-- Second-derivative estimate on an interval. A rational multiplier
regularizes the reciprocal of the phase derivative. -/
theorem phase_arc (a b μ : ℝ) (hab : a ≤ b) (hμ : 0 < μ) (φ p dp : ℝ → ℝ)
    (hφ : ∀ x, HasDerivAt φ (p x) x) (hp : ∀ x, HasDerivAt p (dp x) x)
    (hpc : Continuous dp) (hl : ∀ x ∈ Icc a b, μ^2 ≤ dp x) :
    ‖∫ x in a..b, Packet.waveR (φ x)‖ ≤
      (Real.pi + (2+Real.pi)/‖mode 1‖)/μ := by
  let E : ℝ → ℂ := fun x => Packet.waveR (φ x)
  let V : ℝ → ℂ := fun x => reg μ (p x)
  let V' : ℝ → ℂ := fun x => ((regD μ (p x)*dp x : ℝ):ℂ)
  let E' : ℝ → ℂ := fun x => mode 1*(p x:ℂ)*E x
  let Q : ℝ → ℝ := fun x => μ^2/(p x^2+μ^2)
  let R : ℝ → ℝ := fun x => dp x/(p x^2+μ^2)
  have hP : Continuous p := continuous_iff_continuousAt.mpr (fun x => (hp x).continuousAt)
  have hVE (x : ℝ) : HasDerivAt V (V' x) x := by
    exact (((reg_deriv μ (p x) hμ).comp x (hp x)).ofReal_comp)
  have hEE (x : ℝ) : HasDerivAt E (E' x) x := Packet.waveR_deriv (hφ x)
  have hVc : Continuous V := continuous_iff_continuousAt.mpr (fun x => (hVE x).continuousAt)
  have hEc : Continuous E := continuous_iff_continuousAt.mpr (fun x => (hEE x).continuousAt)
  have hVc' : Continuous V' := by
    unfold V' regD
    have h₁ : Continuous fun x => μ^2-p x^2 := continuous_const.sub (hP.pow 2)
    have h₂ : Continuous fun x => (p x^2+μ^2)^2 := ((hP.pow 2).add continuous_const).pow 2
    have hn (x : ℝ) : (p x^2+μ^2)^2 ≠ 0 := by positivity
    exact Complex.continuous_ofReal.comp ((h₁.div h₂ hn).mul hpc)
  have hEc' : Continuous E' :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hP)).mul hEc
  have hQ : Continuous Q := continuous_const.div ((hP.pow 2).add continuous_const)
    (fun x => by positivity)
  have hR : Continuous R := hpc.div ((hP.pow 2).add continuous_const) (fun x => by positivity)
  have hEr (x : ℝ) : ‖E x‖ = 1 := Packet.waveR_norm _
  have hVV (x : ℝ) : ‖V x‖ ≤ 1/μ := by
    simpa only [V, Complex.norm_real,Real.norm_eq_abs] using reg_bound μ (p x) hμ
  have hM : 0 < ‖mode 1‖ := by rw [norm_mode]; norm_num; positivity
  have hi (x : ℝ) : E x = (mode 1)⁻¹*(V x*E' x)+(Q x:ℂ)*E x := by
    unfold V E' Q reg
    have hdn : ((p x:ℂ)^2+(μ:ℂ)^2) ≠ 0 := by exact_mod_cast (by positivity : (p x)^2+μ^2>0).ne'
    push_cast
    field_simp [norm_pos_iff.mp hM,hdn]
  have hpart := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := b) hVc.continuousOn hEc.continuousOn (fun x _ => hVE x)
    (fun x _ => hEE x) (hVc'.intervalIntegrable _ _) (hEc'.intervalIntegrable _ _)
  have har : (∫ x in a..b, R x) ≤ Real.pi/μ := arctan_primitive hp μ hμ a b hpc
  have hnon (x : ℝ) : 0 ≤ Q x := by unfold Q; positivity
  have hI : ‖∫ x in a..b, (Q x:ℂ)*E x‖ ≤ Real.pi/μ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    simp_rw [norm_mul,hEr,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hnon _)]
    apply le_trans _ har
    exact intervalIntegral.integral_mono_on hab (hQ.intervalIntegrable _ _)
      (hR.intervalIntegrable _ _) (fun x hx => div_le_div_of_nonneg_right (hl x hx) (by positivity))
  have hII : ‖∫ x in a..b, V' x*E x‖ ≤ Real.pi/μ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    simp_rw [norm_mul,hEr,mul_one]
    apply le_trans _ har
    exact intervalIntegral.integral_mono_on hab (hVc'.norm.intervalIntegrable _ _)
      (hR.intervalIntegrable _ _) (fun x hx => by
        have hh := (sq_nonneg μ).trans (hl x hx)
        change ‖((regD μ (p x)*dp x : ℝ):ℂ)‖ ≤ R x
        rw [Complex.ofReal_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg hh]
        exact (mul_le_mul_of_nonneg_right (regD_bound μ (p x) hμ) hh).trans_eq
          (by unfold R; ring))
  have hbd : ‖V b*E b - V a*E a‖ ≤ 2/μ := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,hEr b,hEr a,mul_one,mul_one,show 2/μ = 1/μ+1/μ by ring]
    exact add_le_add (hVV b) (hVV a)
  have hA : ‖∫ x in a..b, V x*E' x‖ ≤ (2+Real.pi)/μ := by
    rw [hpart,add_div]
    exact (norm_sub_le _ _).trans (add_le_add hbd hII)
  have hint : (∫ x in a..b, E x) =
      (mode 1)⁻¹*(∫ x in a..b, V x*E' x) + ∫ x in a..b, (Q x:ℂ)*E x := by
    conv_lhs => congr; ext x; rw [hi]
    rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul]
    · exact ((hVc.mul hEc').const_mul _).intervalIntegrable _ _
    · exact ((Complex.continuous_ofReal.comp hQ).mul hEc).intervalIntegrable _ _
  rw [hint]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_inv]
  exact (add_le_add (mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hM.le)) hI).trans_eq (by ring)

end KAM.II.Pure




