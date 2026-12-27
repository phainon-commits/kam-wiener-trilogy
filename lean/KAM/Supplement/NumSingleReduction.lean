import KAM.Supplement.NumAmplitude

noncomputable section
namespace KAM.Supplement

open KAM.III.Profile Set

theorem cosine_score_wrong_carrier (z : ℝ) (b : ℤ) (hb : b ≠ 1) :
    B b (cosinePhase z) < 7 := by
  let u := ‖unitCoeff (phaseExp (cosinePhase z)) (1-b)‖
  let c := Real.sqrt (1/2)
  have hc2 : c^2=(1/2:ℝ) := Real.sq_sqrt (by norm_num)
  have hc : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hB := phase_energy (cosinePhase z) b ({1,2*b-1}:Finset ℤ)
  have hne : (1:ℤ) ≠ 2*b-1 := by omega
  rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hne),Finset.sum_singleton] at hB
  rw [show 2*b-1-b=-(1-b) by omega,cosineExp_fourier_even] at hB
  change u^2+u^2 ≤ 1 at hB
  have hu : u ≤ c := le_of_sq_le_sq (by linarith only [hB,hc2]) hc.le
  have hW : (2.75:ℝ) ≤ W := by linarith only [peak_interval.1]
  have hm := mul_le_mul_of_nonneg_right hW hc.le
  have hs := phaseScore_head_cap (cosinePhase z) b hc (show c^2+c^2=1 by linarith only [hc2]) hm hu
  have hnum : ((6.8542:ℝ)+2.75)*c < 7 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [mul_pow,hc2]
    norm_num
  refine hs.trans_lt (lt_of_le_of_lt ?_ hnum)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add peak_interval.2.le le_rfl) hc.le

theorem cosine_score_large_amplitude {z : ℝ} (hz : 1 ≤ z) :
    B 1 (cosinePhase z) < 7.14 := by
  have hu : ‖unitCoeff (phaseExp (cosinePhase z)) ((1:ℤ)-1)‖ ≤ (0.8:ℝ) := by
    rw [sub_self,← harmonicDerivative_zero,modeHarmonic_zero]
    simpa [Complex.norm_real,Real.norm_eq_abs] using modeBessel_J0_le_large hz
  refine (phaseScore_head_cap _ _ (a:=0.8) (c:=0.6) (by norm_num)
    (by norm_num) (by linarith only [peak_interval.1]) hu).trans_lt ?_
  linarith only [peak_interval.2]

theorem Zd_one_eq_iSup_cosine :
    Zd 1 = ⨆ z : Icc (0:ℝ) 1, B 1 (cosinePhase z) := by
  let f := fun z : Icc (0:ℝ) 1 => B 1 (cosinePhase z)
  have hb : BddAbove (Set.range f) := by
    refine ⟨K,?_⟩
    rintro _ ⟨z,rfl⟩
    exact B_le_K _ _
  have hsamp : (7.14:ℝ) < ⨆ z : Icc (0:ℝ) 1, f z :=
    cosine_sample_gt_714.trans_le (le_ciSup hb ⟨0.45,by norm_num⟩)
  refine le_antisymm (csSup_le (Zd_candidates_nonempty 1) ?_) ?_
  · rintro _ ⟨b,p,hp,rfl⟩
    rw [first_harmonic_score (degree_one_firstHarmonic hp)]
    by_cases h : b=1
    · subst b
      by_cases hz : p.cost ≤ 1
      · exact le_ciSup hb ⟨p.cost,⟨p.cost_nonneg,hz⟩⟩
      · exact (cosine_score_large_amplitude (le_of_not_ge hz)).le.trans hsamp.le
    · exact (cosine_score_wrong_carrier p.cost b h).le.trans
        ((by norm_num : (7:ℝ) ≤ 7.14).trans hsamp.le)
  · exact ciSup_le (fun z => B_le_Zd (degree_cosinePhase z) _)

end KAM.Supplement
