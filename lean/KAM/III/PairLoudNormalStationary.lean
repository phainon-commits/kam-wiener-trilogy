import KAM.III.PairLoudNormalBudget
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
namespace KAM.III.History.LoudPhase
open KAM.III.History.Loud MeasureTheory Set Filter
open scoped Topology

private theorem compact_integral_bound {B : ℝ} {f : ℝ → ℂ}
    (hf : Continuous f) (hB : ∀ x, ‖f x‖ ≤ B) (hfS : ∀ x, f x ≠ 0 → |x| ≤ 2) :
    Integrable f ∧ (∫ x, ‖f x‖) ≤ 4*B := by
  let S := Icc (-2:ℝ) 2
  have hSupp : Function.support f ⊆ S := fun x hx => abs_le.mp (hfS x hx)
  have hComp : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal hSupp isClosed_Icc)
  have hI : Integrable f volume := hf.integrable_of_hasCompactSupport hComp
  refine ⟨hI,?_⟩
  have hInd : Integrable (S.indicator (fun _ => B)) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const measure_Icc_lt_top.ne
  have H := integral_mono hI.norm hInd (fun x => ?_)
  · rw [integral_indicator measurableSet_Icc,setIntegral_const] at H
    have hVol : (volume : Measure ℝ).real S=4 := by unfold Measure.real S; rw [Real.volume_Icc]; norm_num
    rwa [hVol,smul_eq_mul] at H
  · by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact hB x
    · rw [indicator_of_notMem hx,show f x=0 from by by_contra h; exact hx (hSupp h),norm_zero]

private theorem deriv_supported {f : ℝ → ℂ} {x : ℝ}
    (hS : ∀ y, f y ≠ 0 → |y| ≤ 2) (hx : ¬ |x| ≤ 2) : deriv f x=0 := by
  have hLoc : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds (lt_of_not_ge hx)] with y hy
    by_contra h
    exact (not_le.mpr hy) (hS y h)
  rw [hLoc.deriv_eq,deriv_const]

/-- Stationary contribution of a common compact amplitude. -/
theorem normal_stationary_uniform {M a : ℝ} (ha : 0 < a) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 1 ≤ R₀ ∧ ∀ {η R : ℝ} {A : ℝ → ℂ},
      |η| < δ → R₀ ≤ R → IteratedBudget 2 M A →
      a ≤ ‖A 0‖ → (∀ x, A x ≠ 0 → |x| ≤ 1) →
      a/(6*Real.sqrt R) ≤ ‖∫ x, A x*quadraticWave R (stationaryCoordinate η 0 x)‖ := by
  obtain ⟨δ,hδ,hS⟩ := normalCorrection_small 3 (e:=1/2) (by norm_num)
  obtain ⟨C,hC,hInv⟩ := normal_amplitude_budget
  let B := C*M
  let D := 14*B+8*B+B*((∫ x, ‖gaussianBump x‖)+(∫ x, ‖gaussianBumpD x‖))
  let E := max 0 (4*D/((2/3:ℝ)*a))
  refine ⟨δ,max 1 (E^2),hδ,le_max_left _ _,fun {η R A} hη hR hA hA₀ hA_S => ?_⟩
  have hR₁ := (le_max_left _ _).trans hR
  have hRs : E ≤ Real.sqrt R := by
    have H := Real.sqrt_le_sqrt ((le_max_right 1 (E^2)).trans hR)
    rwa [Real.sqrt_sq (le_max_left _ _)] at H
  have hLarge : 4*D ≤ (2/3:ℝ)*a*Real.sqrt R := by
    have h := (le_max_right 0 (4*D/((2/3:ℝ)*a))).trans hRs
    have := (div_le_iff₀ (by positivity : 0 < (2/3:ℝ)*a)).mp h
    linarith only [this,mul_comm (Real.sqrt R) ((2/3:ℝ)*a)]
  obtain ⟨v,hvd,hvm,hvR,hvL,hV⟩ := hInv (hS η hη)
  obtain ⟨hB,hBS,hB₀⟩ := hV hA hA_S
  let F := pullAmplitude v A
  have hFs (x : ℝ) (hx : F x ≠ 0) : |x| ≤ 2 := by
    apply hBS
    intro h
    exact hx (by simp [F,pullAmplitude,h])
  have hF' := IteratedBudget.deriv' (n:=1) hB
  have hF'' := IteratedBudget.deriv' (n:=0) hF'
  have hdiff₁ := hB.1.differentiable (by norm_cast)
  have hdiff₂ := hF'.1.differentiable (by norm_cast)
  have hz (g : ℝ → ℂ) (h : ∀ j ≤ 1, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ B) (x : ℝ) :
      ‖g x‖ ≤ B := by simpa only [norm_iteratedFDeriv_zero] using h 0 (by decide) x
  have hboundF (x : ℝ) : ‖F x‖ ≤ B := hz F (fun j hj => hB.2 j (by omega)) x
  have hboundF' := hz (deriv F) hF'.2
  have hboundF'' (x : ℝ) : ‖deriv (deriv F) x‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero] using hF''.2 0 (by decide) x
  obtain ⟨hI,hI_B⟩ := compact_integral_bound hB.1.continuous hboundF hFs
  obtain ⟨hI',hI_B'⟩ := compact_integral_bound hF'.1.continuous hboundF' (fun x => by
    intro hx; by_contra hn; exact hx (deriv_supported hFs hn))
  have hab := (mul_le_mul_of_nonneg_left hA₀ (by norm_num : (0:ℝ)≤2/3)).trans hB₀
  have hn : (∫ x, ‖F x‖)+(∫ x, ‖deriv F x‖) ≤ 8*B := by linarith only [hI_B,hI_B']
  have H := stationary_of_budgets hR₁ hab hI hI' (fun x => (hdiff₁ x).hasDerivAt)
    (fun x => (hdiff₂ x).hasDerivAt) hF''.1.continuous (hboundF 0) hboundF' hboundF'' hn hLarge
  rw [normalMap_integral hvd hvm hvR hvL hA_S]
  simpa only [show (2/3:ℝ)*a/(4*Real.sqrt R)=a/(6*Real.sqrt R) by ring] using H

end KAM.III.History.LoudPhase
