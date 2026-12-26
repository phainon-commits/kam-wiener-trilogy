import KAM.I.JacobiWaveSpec
import KAM.I.FitIncrement

/-! Normalizing the difference of two exact solution disks. -/
open Filter Topology Metric
noncomputable section
namespace KAM.I.Fit
open Grid
open Wiener (X L1)
open Jet (SolutionDisk)

variable {ω s R B : ℝ} {f e : Strip.Seq} {U V : ℂ → L1}

def deltaCurve (R : ℝ) (U V : ℂ → L1) := fun z => R⁻¹ • (U z - V z)

theorem normalized (hp : 0 < R) (hU : SolutionDisk ω s f U) (hV : SolutionDisk ω s e V)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖U z - V z‖ ≤ R * B)
    (hr : ∀ z : ℝ, 0 < z → z ≤ 1/2 → U z ∈ X ∧ V z ∈ X) :
    Increment (deltaCurve R U V) B := by
  constructor
  · have h := hU.hol.sub hV.hol
    unfold deltaCurve
    change DiffContOnCl ℂ (fun z => ((R⁻¹:ℝ):ℂ) • (U z - V z)) (ball 0 1)
    exact ⟨h.differentiableOn.const_smul ((R⁻¹:ℝ):ℂ),h.continuousOn.const_smul ((R⁻¹:ℝ):ℂ)⟩
  · intro z hz
    rw [deltaCurve,norm_smul,norm_inv,Real.norm_of_nonneg hp.le,inv_mul_le_iff₀ hp]
    exact hb z hz
  · simp [deltaCurve,hU.zero,hV.zero]
  · intro x hx hx'
    obtain ⟨hu,hv⟩ := hr x hx hx'.le
    exact X.smul_mem _ (X.sub_mem hu hv)

theorem delta_shift (hp : 0 < R) (hU : SolutionDisk ω s f U) (hV : SolutionDisk ω s e V)
    (h : Increment (deltaCurve R U V) B) (n : ℕ) :
    diskCoeff (deltaCurve R U V) (n+1) =
      R⁻¹ • (diskCoeff U (n+1) - diskCoeff V (n+1)) := by
  obtain ⟨A,hA⟩ := hU.bounded
  obtain ⟨D,hD⟩ := hV.bounded
  let a := fun i => diskCoeff U (i+1)
  let b := fun i => diskCoeff V (i+1)
  apply row_match (a := fun i => diskCoeff (deltaCurve R U V) (i+1))
    (b := fun i => R⁻¹ • (a i-b i)) (f := fun x => x⁻¹ • deltaCurve R U V x)
    (B := 2*B) (D := R⁻¹*(2*A+2*D)) n
  · intro x hx hx'
    rw [mul_comm]
    exact shift_bound h.hd h.bound h.zero hx hx' _
  intro x hx hx'
  have h1 := shift_bound hU.hol (fun z hz => hA z hz.le) hU.zero hx hx' (n+1)
  have h2 := shift_bound hV.hol (fun z hz => hD z hz.le) hV.zero hx hx' (n+1)
  have he : x⁻¹ • deltaCurve R U V x = R⁻¹ • (x⁻¹ • U x - x⁻¹ • V x) := by
    rw [deltaCurve,← smul_sub,smul_smul,smul_smul,mul_comm]
  rw [he,row_linear,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),sub_sub_sub_comm]
  apply (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2))
    (by positivity : 0 ≤ R⁻¹)).trans
  exact le_of_eq (by ring)

end KAM.I.Fit
