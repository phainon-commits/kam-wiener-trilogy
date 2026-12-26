import KAM.III.ProfileProjection

/-! Parseval control of the squared error after projection. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory Set
open scoped ComplexConjugate

def tailSeq (D : ℕ) (f : Seq) (j : ℤ) : ℂ := if D < j.natAbs then f j else 0

theorem tail_mem {f : Seq} (hf : Mem 0 f) (D : ℕ) : Mem 0 (tailSeq D f) := by
  change Summable (fun j => weight 0 j*‖tailSeq D f j‖)
  exact hf.summable.of_nonneg_of_le (fun j => mul_nonneg (weight_pos _ _).le (norm_nonneg _))
    (fun j => by
      unfold tailSeq
      split
      · exact le_rfl
      · rw [norm_zero,mul_zero]
        exact mul_nonneg (weight_pos _ _).le (norm_nonneg _))

theorem tail_real (D : ℕ) {f : Seq} (hf : RealSeq f) :
    RealSeq (tailSeq D f) := fun j => by
  simp only [tailSeq,Int.natAbs_neg]
  split
  · exact hf j
  · rw [map_zero]

theorem eval_split_at_mean {f : Seq} (hf : Mem 0 f) (hr : RealSeq f)
    (D : ℕ) (x : ℝ) :
    eval f x = (projectPhase D f hr).val x + eval (tailSeq D f) x + f 0 := by
  let p := projectPhase D f hr
  let t := tailSeq D f
  let c := spike 0 (f 0)
  have hc : Mem 0 c := summable_spike _ _ _
  have ht : Mem 0 t := tail_mem hf D
  have hsplit : f = p.seq + t + c := by
    funext j
    change f j = phaseProjection D f j + tailSeq D f j + spike 0 (f 0) j
    by_cases h : j = 0
    · subst j
      simp [phaseProjection,tailSeq,spike]
    · have h' : 0 < j.natAbs := by omega
      rw [phaseProjection,tailSeq,spike,if_neg h]
      by_cases hs : j.natAbs ≤ D
      · rw [if_pos ⟨h',hs⟩,if_neg (not_lt_of_ge hs),add_zero,add_zero]
      · rw [if_neg (fun h => hs h.2),if_pos (lt_of_not_ge hs),zero_add,add_zero]
  have hz : |(x:ℂ).im| ≤ 0 := by simp
  conv_lhs => rw [hsplit]
  rw [(p.stripMem.add ht).1.eval_add hc hz,p.stripMem.eval_add ht hz]
  rw [show eval c x = f 0 by simp [c,eval_spike]]
  rw [← p.real.eval_real x]
  rfl

theorem unitParseval {f : Seq} (hf : Mem 0 f) :
    HasSum (fun j => ‖f j‖^2) (∫ x in (0:ℝ)..1, ‖eval f x‖^2) := by
  let : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hc := hf.continuous_eval le_rfl
  have hLp : MemLp (fun x : ℝ => eval f x) 2 (volume.restrict (Ioc (0:ℝ) 1)) :=
    MemLp.of_bound hc.aestronglyMeasurable (size 0 f)
      (Filter.Eventually.of_forall (fun x => hf.eval_bound (z:=x) (by simp)))
  have he (j : ℤ) : fourierCoeffOn (a:=0) (b:=1) zero_lt_one (fun x : ℝ => eval f x) j = f j := by
    rw [← coeff_as_Fourier,unitCoeff]
    simp_rw [← wave_conjugate]
    exact hf.fourier le_rfl j
  have h := hasSum_sq_fourierCoeffOn zero_lt_one hLp
  simp only [he,sub_zero,inv_one,one_smul] at h
  exact h

theorem projection_tail_energy {f : Seq} (hf : Mem 0 f) {D : ℕ} (hD : 0 < D)
    {A : ℝ} (_hA : 0 ≤ A) (h : ∀ j : ℤ, |(j:ℝ)|^2*‖f j‖ ≤ A) :
    (∫ x in (0:ℝ)..1, ‖eval (tailSeq D f) x‖^2) ≤ 2*A^2*((D:ℝ)^3)⁻¹ := by
  obtain ⟨hs,hT⟩ := quartic_tail_int hD
  have hdom (j : ℤ) :
      ‖tailSeq D f j‖^2 ≤ A^2*(if D < j.natAbs then (|(j:ℝ)|^4)⁻¹ else 0) := by
    unfold tailSeq
    split
    · rename_i hj
      have hj' : j ≠ 0 := by omega
      have hjc : (j:ℝ) ≠ 0 := by exact_mod_cast hj'
      have hp := abs_pos.mpr hjc
      have hB : ‖f j‖ ≤ A/|(j:ℝ)|^2 := (le_div_iff₀ (sq_pos_of_pos hp)).2 (by
        simpa only [mul_comm] using h j)
      refine (pow_le_pow_left₀ (norm_nonneg _) hB 2).trans_eq ?_
      rw [div_pow]
      ring
    · simp
  have hParseval := unitParseval (tail_mem hf D)
  rw [← hParseval.tsum_eq]
  refine (hParseval.summable.tsum_le_tsum hdom (hs.mul_left (A^2))).trans ?_
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hT (sq_nonneg A)).trans_eq (by ring)

end KAM.III.Profile
