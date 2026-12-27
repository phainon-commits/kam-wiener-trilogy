import KAM.Supplement.BandConvolution
import KAM.III.ProfileTransitionRealError

/-! The exact carrier of the slope-modulated lattice displacement. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III KAM.III.Profile

theorem band_phase_modulated_carrier {P M L : ℕ} (hP : 0 < P) (hL : 0 < L)
    (p : Phase) (hp : degree M p) {u : Strip.Seq} (hu : Mem 0 u) (hd : Mem 0 (D u))
    (hreal : RealSeq u) (x : ℝ) :
    let A := Newton.slope u
    let U := u+conv A (phaseDisplacement P L p)
    eval (carrier (L:ℤ) U) x =
      eval (carrier (L:ℤ) u) x * Complex.exp ((((eval A x).re*p.val ((P:ℝ)*x):ℝ):ℂ)*Complex.I) := by
  let A := Newton.slope u
  let Y := phaseDisplacement P L p
  have hA := mem_slope hd
  have hAr : RealSeq A := unit_real.plus hreal.differentiated
  have hY : Mem 0 Y := band_phase_displacement_mem P M L p hp
  have hYr := phaseDisplacement_real P L p
  have hAY := (hA.product hY le_rfl).1
  have hU := (hu.add hAY).1
  have hEval : eval (conv A Y) x =
      ((((eval A x).re*p.val ((P:ℝ)*x))/(2*Real.pi*L):ℝ):ℂ) := by
    rw [hA.eval_conv hY (by simp),← hAr.eval_real x,← hYr.eval_real x,
      eval_phase_displacement hP L p hp]
    simp only [Complex.ofReal_re]
    push_cast
    ring
  dsimp only
  rw [eval_carrier hU _ (by simp),eval_carrier hu _ (by simp),Newton.lift,
    hu.eval_add hAY (by simp),← add_assoc,wave_translate,hEval]
  have hPhase : wave (L:ℤ) ((((eval A x).re*p.val ((P:ℝ)*x))/(2*Real.pi*L):ℝ):ℂ) =
      Complex.exp (((((eval A x).re*p.val ((P:ℝ)*x)):ℝ):ℂ)*Complex.I) := by
    unfold wave mode
    congr 1
    push_cast
    have hL' : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  rw [hPhase]
  try rfl

end KAM.Supplement
