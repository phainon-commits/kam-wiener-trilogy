import KAM.III.ProfileShiftMeasure
import KAM.III.ProfileFinite
import KAM.II.PureRows
import KAM.III.PairLoudGenuine

/-! Exact compressed coefficients and their real-phase perturbation bound. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet Set MeasureTheory Filter

def shiftedIdeal (P Q : ℕ) (b : ℤ) (p : Phase) (ζ : ℂ) (x : ℝ) : ℂ :=
  ζ*wave ((Q:ℤ)+b*(P:ℤ)) x*phaseExp p ((P:ℝ)*x)

theorem shiftedIdeal_norm (P Q : ℕ) (b : ℤ) (p : Phase) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (x : ℝ) :
    ‖shiftedIdeal P Q b p ζ x‖ = 1 := by
  simp [shiftedIdeal,hζ,wave_real,phaseExp_norm]

theorem shiftedIdeal_coefficient {P Q : ℕ} (hP : 0 < P) (b n : ℤ) (p : Phase)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖unitCoeff (shiftedIdeal P Q b p ζ) ((Q:ℤ)+n*(P:ℤ))‖ =
      ‖unitCoeff (phaseExp p) (n-b)‖ := by
  have hc : Continuous (phaseExp p) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp p.continuous).mul continuous_const)
  have hper : Function.Periodic (phaseExp p) 1 := fun x => by
    simp only [phaseExp,p.periodic x]
  have hd : (P:ℤ) ∣ (n-b)*(P:ℤ) := dvd_mul_left _ _
  have H := Pure.compressed_row P hP (phaseExp p) hc hper ((n-b)*(P:ℤ))
  have hQuot : ((n-b)*(P:ℤ))/(P:ℤ) = n-b := Int.mul_ediv_cancel _ (by exact_mod_cast hP.ne')
  rw [if_pos hd,hQuot] at H
  unfold unitCoeff shiftedIdeal
  have he (x : ℝ) : ζ*wave ((Q:ℤ)+b*(P:ℤ)) x*phaseExp p ((P:ℝ)*x) *
      wave (-((Q:ℤ)+n*(P:ℤ))) x =
      ζ*(phaseExp p ((P:ℝ)*x)*wave (-((n-b)*(P:ℤ))) x) := by
    calc
      _ = ζ*phaseExp p ((P:ℝ)*x)*
        (wave ((Q:ℤ)+b*(P:ℤ)) x*wave (-((Q:ℤ)+n*(P:ℤ))) x) := by ring
      _ = _ := by
        rw [← wave_add,show (Q:ℤ)+b*P+-((Q:ℤ)+n*P) = -((n-b)*(P:ℤ)) by ring,mul_assoc]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,H,norm_mul,hζ,one_mul]

theorem coefficient_from_good_phase {P Q D : ℕ} (hP : 0 < P) (hD : 0 < D)
    {ε η : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1/2) (hη : 0 ≤ η)
    (b n : ℤ) (p : Phase) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (F : ℝ → ℂ) (hF : Continuous F) (hFn : ∀ x, ‖F x‖ = 1)
    (hgood : ∀ x, Int.fract ((D:ℝ)*x) ∈ Icc ε (1-ε) →
      ‖F x-shiftedIdeal P Q b p ζ x‖ ≤ η) :
    ‖unitCoeff (phaseExp p) (n-b)‖-(η+4*ε) ≤
      ‖unitCoeff F ((Q:ℤ)+n*(P:ℤ))‖ := by
  let I := shiftedIdeal P Q b p ζ
  let j := (Q:ℤ)+n*(P:ℤ)
  have hI : Continuous I := (continuous_const.mul (wave_continuous _)).mul
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp p.continuous).mul
      continuous_const)).comp (continuous_const.mul continuous_id))
  have hbound (x : ℝ) : ‖F x-I x‖ ≤ η+2*sawBad ε ((D:ℝ)*x) := by
    by_cases h : Int.fract ((D:ℝ)*x) ∈ Icc ε (1-ε)
    · simpa only [sawBad,if_pos h,mul_zero,add_zero] using hgood x h
    · simp only [sawBad,if_neg h,mul_one]
      exact (norm_sub_le _ _).trans (by rw [hFn,shiftedIdeal_norm P Q b p hζ]; linarith)
  have hBadInt : IntervalIntegrable (fun x : ℝ => sawBad ε ((D:ℝ)*x)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    let B (x : ℝ) := sawBad ε ((D:ℝ)*x)
    have hB : Measurable B := (sawBad_measurable ε).comp (measurable_const.mul measurable_id)
    exact Integrable.mono' (g := fun _ => (1:ℝ)) (by simp)
      hB.aestronglyMeasurable (Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sawBad_nonneg _ _)]
        exact sawBad_le_one _ _))
  have hSrc : Continuous (fun x => (F x-I x)*wave (-j) x) :=
    (hF.sub hI).mul (wave_continuous _)
  have hInt : ‖unitCoeff F j-unitCoeff I j‖ ≤ η+4*ε := by
    unfold unitCoeff
    have hFInt : IntervalIntegrable (fun x : ℝ => F x*wave (-j) x) volume 0 1 :=
      (hF.mul (wave_continuous _)).intervalIntegrable _ _
    have hIInt : IntervalIntegrable (fun x : ℝ => I x*wave (-j) x) volume 0 1 :=
      (hI.mul (wave_continuous _)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hFInt hIInt]
    simp_rw [← sub_mul]
    have h := intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (a:=(0:ℝ)) (b:=1)
      (f := fun x => (F x-I x)*wave (-j) x) zero_le_one
    refine h.trans ((intervalIntegral.integral_mono_on zero_le_one
      (hSrc.norm.intervalIntegrable _ _) (intervalIntegrable_const.add (hBadInt.const_mul 2))
      (fun x _ => by rw [norm_mul,wave_real,mul_one]; exact hbound x)).trans_eq ?_)
    rw [intervalIntegral.integral_add intervalIntegrable_const (hBadInt.const_mul 2),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      integral_sawBad_scaled hε hε₁ hD]
    norm_num
    ring
  have hnorm := norm_sub_norm_le (unitCoeff I j) (unitCoeff F j)
  rw [norm_sub_rev] at hnorm
  have hId := shiftedIdeal_coefficient (Q:=Q) hP b n p hζ
  change ‖unitCoeff I j‖ = _ at hId
  change _ ≤ ‖unitCoeff F j‖
  linarith only [hInt,hnorm,hId]

theorem axis_carrier_coeff {ω C : ℝ} (a : Assumptions ω 2 1 r 0)
    (reg : Shell.Regime ω 2 1 C r) {G : Wiener.X} (hG : ‖G‖ ≤ Shell.small 2 C r) (L i : ℤ) :
    carrier L (axis ω r 0 G) i =
      unitCoeff (fun x : ℝ => wave L (Shell.realLift (axis ω r 0 G) x)) i := by
  have hS := History.Loud.full_axis a reg hG
  have hR : RealSeq (axis ω r 0 G) := (Jet.unpack_real _ _).2
  have hh := (mem_carrier hS.mem le_rfl L).fourier le_rfl i
  simp_rw [wave_conjugate] at hh
  change unitCoeff (fun x : ℝ => eval (carrier L (axis ω r 0 G)) x) i = _ at hh
  have hF (x : ℝ) : eval (carrier L (axis ω r 0 G)) x =
      wave L (Shell.realLift (axis ω r 0 G) x) := by
    rw [eval_carrier hS.mem _ (by simp),Shell.axis_embedding hR]
  simp_rw [hF] at hh
  exact hh.symm

theorem coefficient_from_shifted_lift {P Q D : ℕ} (hP : 0 < P) (hD : 0 < D)
    {ε η : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1/2) (hη : 0 ≤ η)
    (b n : ℤ) (p : Phase) {h : ℝ → ℝ} (hh : Continuous h)
    (hL : shiftedCarrier P Q D b ≠ 0)
    (hphase : ∀ x, |2*Real.pi*(shiftedCarrier P Q D b:ℝ)*
      (h x-(x+testDisplacement ε P Q D b x))-p.val ((P:ℝ)*x)| ≤ η) :
    ‖unitCoeff (phaseExp p) (n-b)‖-(η+4*ε) ≤
      ‖unitCoeff (fun x => wave (shiftedCarrier P Q D b) (h x)) ((Q:ℤ)+n*(P:ℤ))‖ := by
  let L := shiftedCarrier P Q D b
  let ζ := waveR ((testShift P D b:ℝ)/2)
  let F (x : ℝ) := wave L (h x)
  have hζ : ‖ζ‖ = 1 := waveR_norm _
  have hF : Continuous F := (wave_continuous L).comp hh
  apply coefficient_from_good_phase hP hD hε hε₁ hη b n p hζ F hF (fun x => wave_real _ _)
  intro x hx
  let a := x+testDisplacement ε P Q D b x
  let t := 2*Real.pi*(L:ℝ)*(h x-a)
  let e := p.val ((P:ℝ)*x)
  have he : F x = wave L a*Complex.exp ((t:ℂ)*Complex.I) := by
    unfold F wave mode t
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  have hi : shiftedIdeal P Q b p ζ x = wave L a*Complex.exp ((e:ℂ)*Complex.I) := by
    unfold shiftedIdeal phaseExp e
    have hShift : ζ*wave ((Q:ℤ)+b*(P:ℤ)) x = wave L a := by
      simpa only [ζ,L,a,Complex.ofReal_add] using (testDisplacement_phase hε P Q D b x hL hx).symm
    rw [hShift]
  rw [he,hi,← mul_sub,norm_mul,wave_real,one_mul]
  exact (radians_lipschitz t e).trans (hphase x)

end KAM.III.Profile
