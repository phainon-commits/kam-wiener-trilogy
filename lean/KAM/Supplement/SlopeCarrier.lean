import KAM.Supplement.SlopePhase
import KAM.Supplement.LogOsc
import KAM.II.ColumnCarrier
import KAM.II.LagSeries

/-! From a normalized model of the physical derivative to individual rows. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III
open Wiener (X proj)
open Filter Topology MeasureTheory Real
open scoped ComplexConjugate

variable {u v : Strip.Seq} {L : ℕ}

def carrierRow (u : Strip.Seq) (L : ℕ) (i : ℤ) (x : ℝ) :=
  eval (carrier (L:ℤ) u) x * wave (-i) x

def carrierSlope (u : Strip.Seq) (L : ℕ) (i : ℤ) (x : ℝ) :=
  mode (L:ℤ) * (1 + eval (D u) x) + mode (-i)

lemma carrierRow_integral (hu : Mem 0 u) (i : ℤ) :
    (∫ x in (0:ℝ)..1, carrierRow u L i x) = carrier (L:ℤ) u i := by
  simpa only [carrierRow, wave_neg_conj_lag] using (mem_carrier hu le_rfl (L:ℤ)).fourier le_rfl i

lemma carrierRow_period (u : Strip.Seq) (L : ℕ) (i : ℤ) :
    carrierRow u L i 1 = carrierRow u L i 0 := by
  have h1 := wave_period_lag (-i) 0
  have h2 := eval_periodic (carrier (L:ℤ) u) 0
  rw [zero_add] at h1 h2
  simp only [carrierRow, Complex.ofReal_one, Complex.ofReal_zero, h1, h2]

lemma carrierRow_deriv (hu : Mem 0 u) (hd : Mem 0 (D u)) (i : ℤ) (x : ℝ) :
    HasDerivAt (carrierRow u L i) (carrierRow u L i x * carrierSlope u L i x) x := by
  have he (y : ℝ) : eval (carrier (L:ℤ) u) y = wave (L:ℤ) (Newton.lift u y) :=
    eval_carrier hu _ (by simp)
  have hl : HasDerivAt (fun y : ℝ => Newton.lift u y) (1 + eval (D u) x) x :=
    (hasDerivAt_id' (x:ℂ)).comp_ofReal.add (Shell.deriv_at_axis hu hd x)
  have hw := (wave_deriv_lag (L:ℤ) (Newton.lift u x)).scomp x hl
  have hdw := hw.mul (wave_deriv_lag (-i) (x:ℂ)).comp_ofReal
  simp only [carrierRow, he, carrierSlope]
  simp only [Function.comp_def, smul_eq_mul] at hdw
  convert hdw using 1
  all_goals first | rfl | (funext y; exact congrArg (fun z => z * wave (-i) y) (he y)) | ring

lemma carrierRow_cont (hu : Mem 0 u) (hd : Mem 0 (D u)) (i : ℤ) :
    Continuous (fun x => carrierRow u L i x * carrierSlope u L i x) := by
  have hf : Continuous (carrierRow u L i) := continuous_iff_continuousAt.mpr
    (fun x => (carrierRow_deriv hu hd i x).continuousAt)
  exact hf.mul ((continuous_const.mul
    (continuous_const.add (hd.continuous_eval le_rfl))).add continuous_const)

lemma carrierRow_unit (hu : Mem 0 u) (hr : RealSeq u) (i : ℤ) (x : ℝ) :
    ‖carrierRow u L i x‖ = 1 := by
  rw [carrierRow, norm_mul, wave_real, (carrier_axis hu hr le_rfl L).2 x, mul_one]

/-- The slope is normalized in radians. The arbitrary row is absorbed in a real shift. -/
lemma carrierRow_error (hu : Mem 0 u) (hr : RealSeq u) (hL : 0 < L) (i : ℤ)
    {B δ : ℝ} (hB : 0 < B) (x : ℝ) (he : ‖eval (D u) x - eval v x‖ ≤ B * δ) :
    let R : ℝ := 2 * π * L * B
    let ξ : ℝ := ((i:ℝ) - L) / (L * B)
    ‖carrierRow u L i x * carrierSlope u L i x -
      Complex.I * R * (eval (normalizeSlope B v) x - (ξ:ℂ)) * carrierRow u L i x‖ ≤ R * δ := by
  dsimp only
  have h₀ : (B:ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have h₁ : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hh : carrierSlope u L i x -
      Complex.I * ((2 * π * L * B : ℝ):ℂ) * (eval (normalizeSlope B v) x -
        ((((i:ℝ) - L) / (L * B):ℝ):ℂ)) =
      mode (L:ℤ) * (eval (D u) x - eval v x) := by
    rw [carrierSlope, normalizeSlope, eval_scale, mode,mode]
    push_cast
    field_simp
    ring
  rw [mul_comm (carrierRow u L i x), ← sub_mul, hh, norm_mul, carrierRow_unit hu hr, mul_one,
    norm_mul, norm_mode, Int.cast_natCast, abs_of_nonneg (by positivity), mul_assoc (2 * π * L)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem sparse_carrier_bound (s C : ℝ) :
    ∀ᶠ P : ℝ in atTop, ∀ {m H L : ℕ} {u v : Strip.Seq} {B δ : ℝ},
      Mem 0 u → RealSeq u → Mem 0 (D u) → 0 < L → 0 < B →
      SparseSlope m H (normalizeSlope B v) → (m:ℝ) ≤ 0.000001 * log P + s →
      δ ≤ C * P ^ (-0.002 : ℝ) → (H:ℝ) / (2 * π * L * B) ≤ C * P ^ (-0.002 : ℝ) →
      (∀ x : ℝ, ‖eval (D u) x - eval v x‖ ≤ B * δ) →
      ∀ i : ℤ, ‖carrier (L:ℤ) u i‖ < 0.003 := by
  filter_upwards [small_coefficient s C] with P hh
  intro m H L u v B δ hu hr hd hL hB hs hm hδ hH hE i
  rw [← carrierRow_integral hu]
  exact hh hs hm (((i:ℝ) - L) / (L * B)) (carrierRow_deriv hu hd i)
    (carrierRow_cont hu hd i) (carrierRow_period u L i) (carrierRow_unit hu hr i)
    (by positivity) hδ hH (fun x => carrierRow_error hu hr hL i hB x (hE x))

end KAM.Supplement
