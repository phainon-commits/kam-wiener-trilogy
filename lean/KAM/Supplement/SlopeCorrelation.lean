import KAM.Supplement.SlopeCarrier
import KAM.III.RotationJacobi
import KAM.III.ProfileTail
import KAM.I.JetInverse

/-! An exact autocorrelation formula for the true transported wave. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III
open Wiener (X proj)
open Filter Topology MeasureTheory Real
open scoped ComplexConjugate

variable {u : Strip.Seq} {L : ℕ}

lemma wave_lag_mul (j : ℤ) (z w : ℂ) (hw : conj w = w) :
    wave j z * conj (wave j w) = wave j (z - w) := by
  rw [← wave_flip j hw, wave, wave, wave, ← Complex.exp_add, mode_neg_lag]
  congr 1
  ring

lemma carrier_cross_eval (hu : Mem 0 u) (hr : RealSeq u) (ω : ℝ) (L : ℕ) (x : ℝ) :
    let f := carrier (L:ℤ) u
    eval (translate ω f) x * eval (Strip.reflect f) x =
      wave (L:ℤ) ω * carrierRow (edgeDifference ω u) L L x := by
  have hm := (hu.translate_bound ω).1
  have hd : Mem 0 (edgeDifference ω u) := (hm.sub hu).1
  have h0 : |(x:ℂ).im| ≤ 0 := by simp
  have he : conj (Newton.lift u x) = Newton.lift u x := by
    rw [Newton.lift, ← hr.eval_real x, map_add, Complex.conj_ofReal, Complex.conj_ofReal]
  dsimp only
  rw [eval_translate, eval_reflect, eval_carrier hu _ (by simp), eval_carrier hu _ h0,
    wave_lag_mul _ _ _ he, carrierRow, eval_carrier hd _ h0, wave_neg_conj_lag,
    wave_lag_mul _ _ _ (Complex.conj_ofReal _), ← wave_translate, Newton.lift, Newton.lift,
    Newton.lift, edgeDifference, hm.eval_sub hu h0, eval_translate]
  congr 1
  ring

lemma carrier_cross (hu : Mem 0 u) (hr : RealSeq u) (ω : ℝ) (L : ℕ) :
    let f := carrier (L:ℤ) u
    (∑' j : ℤ, wave j ω * f j * conj (f j)) =
      wave (L:ℤ) ω * carrier (L:ℤ) (edgeDifference ω u) L := by
  let f := carrier (L:ℤ) u
  have hf := mem_carrier hu le_rfl (L:ℤ)
  have ht := (hf.translate_bound ω).1
  have hc := hf.reflect.1
  have hd : Mem 0 (edgeDifference ω u) := ((hu.translate_bound ω).1.sub hu).1
  change (∑' j, wave j ω * f j * conj (f j)) = _
  calc
    _ = conv (translate ω f) (Strip.reflect f) 0 := by
      simp [conv, translate, Strip.reflect]
    _ = _ := by
      rw [← (ht.product hc le_rfl).1.integral_eval le_rfl, ← carrierRow_integral hd,
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      exact (ht.eval_conv hc (z := x) (by simp)).trans (carrier_cross_eval hu hr ω L x)

theorem carrier_parseval (hu : Mem 0 u) (hr : RealSeq u) (L : ℕ) :
    HasSum (fun j : ℤ => ‖carrier (L:ℤ) u j‖ ^ 2) 1 := by
  obtain ⟨hm,he⟩ := carrier_axis hu hr le_rfl L
  simpa only [he,one_pow, intervalIntegral.integral_const, sub_zero, one_smul] using
    Profile.unitParseval hm

lemma dominant_term {f : ℤ → ℂ} (hs : HasSum (fun j => ‖f j‖) 1) (i : ℤ) :
    2 * ‖f i‖ - 1 ≤ ‖∑' j, f j‖ := by
  have ha := hs.summable
  have ht := ha.tsum_eq_add_tsum_ite i
  rw [hs.tsum_eq] at ht
  let g (j : ℤ) := if j = i then (0:ℂ) else f j
  have hg : Summable (fun j => ‖g j‖) := by
    refine ha.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    unfold g
    split <;> simp
  have h₁ := norm_tsum_le_tsum_norm hg
  simp only [g,apply_ite norm,norm_zero] at h₁
  rw [ha.of_norm.tsum_eq_add_tsum_ite i]
  have h₂ := norm_sub_le (f i + ∑' j, g j) (∑' j, g j)
  rw [add_sub_cancel_right] at h₂
  unfold g at h₂
  linarith

theorem carrier_row_edge (hu : Mem 0 u) (hr : RealSeq u) (ω : ℝ) (L : ℕ) (i : ℤ) :
    2 * ‖carrier (L:ℤ) u i‖ ^ 2 - 1 ≤ ‖carrier (L:ℤ) (edgeDifference ω u) L‖ := by
  let f := carrier (L:ℤ) u
  let g (j : ℤ) := wave j ω * f j * conj (f j)
  have hg (j : ℤ) : ‖g j‖ = ‖f j‖ ^ 2 := by
    unfold g
    rw [norm_mul, norm_mul, wave_real, one_mul, Complex.norm_conj, sq]
  have hs : HasSum (fun j => ‖g j‖) 1 := by
    simp only [hg]
    exact carrier_parseval hu hr L
  have h := dominant_term hs i
  have he : (∑' j, g j) = wave (L:ℤ) ω * carrier (L:ℤ) (edgeDifference ω u) L :=
    carrier_cross hu hr ω L
  rw [hg,he,norm_mul,wave_real,one_mul] at h
  exact h

end KAM.Supplement
