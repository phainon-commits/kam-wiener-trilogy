import KAM.II.LiftDisk
import KAM.I.WienerReal
import KAM.I.FitHol

/-! The real Banach-valued derivative and its Fourier identification. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}


theorem column_derivative (h : Shell.Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hL : 0 < L) (hf : ‖f‖ ≤ Shell.small τ C r) (hp : proj L f = f)
    (hH : proj L H = H) :
    HasDerivAt (fun y : ℝ => Shell.actual ω r s (f + y • H)) (column ω r s f H) 0 := by
  obtain ⟨R,hR,U,hu,hsol,he⟩ := axis_disk h hw hs hL hf hp hH
  have hz : ((0:ℝ):ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa using hR
  have hb : Bound (Metric.ball 0 R) (Shell.radius (4*L)) (1/16) U :=
    fun z h' => ⟨(hsol z h').mem,(norm_by_derivative (hsol z h').deriv
      (hsol z h').normalized).trans (hsol z h').small⟩
  have hd := (Fit.chart_hol hs (Shell.radius_pos (by positivity)) Metric.isOpen_ball hu hb
    ).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have ha := Wiener.realProj.differentiableAt.comp (0:ℝ)
    ((hd.restrictScalars ℝ).comp (0:ℝ) Complex.ofRealCLM.differentiableAt)
  apply DifferentiableAt.hasDerivAt
  apply ha.congr_of_eventuallyEq
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually
    (Metric.isOpen_ball.eventually_mem hz)] with y hy
  change Shell.actual ω r s (f + y • H) = Wiener.realProj (Fit.chart s (U y))
  rw [← he y hy]
  exact ((congrArg Wiener.realProj (Fit.chart_coeff s
    (Shell.actual ω r s (f+y • H)).val)).trans (Wiener.realProj_embed _)).symm

def readRow (s : ℝ) (i : ℤ) : X →L[ℝ] ℂ :=
  ((LinearMap.proj i).comp (Jet.unpack s)).mkContinuous
    (‖(Wiener.weight s i:ℂ)‖⁻¹) (by
      intro x
      change ‖x.val i / (Wiener.weight s i:ℂ)‖ ≤ _
      rw [norm_div,div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (Wiener.norm_apply_le _ _) (by positivity))

theorem column_jacobi (h : Shell.Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hL : 0 < L) (hf : ‖f‖ ≤ Shell.small τ C r) (hp : proj L f = f)
    (hH : proj L H = H) {b : Strip.Seq} (hm : Mem ((1/64:ℝ)/L) b)
    (ha : conv (jacobi ω (axis ω r s f)) b = unit) (hn : 1/2 ≤ ‖b 0‖) :
    Jet.unpack s (column ω r s f H) =
      JacobiResponse ω (axis ω r s f) b (compose (Jet.unpack r H) (axis ω r s f)) := by
  obtain ⟨R,hR,U,hu,hsol,he⟩ := axis_disk h hw hs hL hf hp hH
  have hz : ((0:ℝ):ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa using hR
  have he₀ := he 0 hz
  rw [zero_smul,add_zero] at he₀
  rw [he₀] at ha ⊢
  rw [show (1/64:ℝ)/L = Shell.radius (4*L) by unfold Shell.radius; ring] at hm
  funext i
  have hd := (readRow s i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (column_derivative h hw hs hL hf hp hH)
  have hd' := (hu.affine_derivative Metric.isOpen_ball (Shell.radius_pos (by positivity))
    hz (force_of_proj r hp) (force_of_proj r hH) hsol hw hm ha hn i).comp_ofReal
  apply hd.unique
  apply hd'.congr_of_eventuallyEq
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually
    (Metric.isOpen_ball.eventually_mem hz)] with y hy
  exact congrFun (he y hy) i

end KAM.II
