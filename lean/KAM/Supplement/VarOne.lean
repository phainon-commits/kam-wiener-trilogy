import KAM.Supplement.VarParam
import KAM.Supplement.VarScoreEnergy
import KAM.III.ProfileBesselPositive
import KAM.III.PairQuietPoisson

/-! A single observed harmonic gives its best score at frequency one. -/
noncomputable section
namespace KAM.Supplement

open KAM.I.Strip KAM.III.Profile
open scoped ComplexConjugate

theorem degree_cosinePhase (z : ℝ) : degree 1 (cosinePhase z) := by
  intro j hj
  have h₀ : j ≠ 1 := by omega
  have h₁ : j ≠ -1 := by omega
  simp [cosinePhase,cosineSeq,h₀,h₁]

theorem degree_one_firstHarmonic {p : Phase} (hp : degree 1 p) :
    FirstHarmonic p := by
  intro j hn hp'
  by_cases h : j=0
  · simpa only [h] using p.mean_zero
  · exact hp j (by omega)

theorem cosine_sample_gt_714 : (7.14:ℝ) < B 1 (cosinePhase 0.45) := by
  let z : ℝ := 0.45
  let f : ℤ → ℝ := fun j => w j * besselJ (j-1).natAbs z
  have hz : 0 ≤ z := by norm_num [z]
  have hz' : z ≤ 1 := by norm_num [z]
  have ha (n : ℕ) : besselTerm n 0 z-besselTerm n 1 z ≤ besselJ n z := by
    have he := (besselTerm_antitone hz hz' n).alternating_series_le_tendsto
      (besselTerm_summable hz hz' n).tendsto_alternating_series_tsum 1
    change _ ≤ besselJ n z at he
    simpa [Finset.sum_range_succ] using he
  have h0 : (0.949375:ℝ) ≤ besselJ 0 z := by
    refine le_trans ?_ (ha 0)
    norm_num [besselTerm,z,Nat.factorial_succ]
  have h1 : (0.2193:ℝ) ≤ besselJ 1 z := by
    refine le_trans ?_ (ha 1)
    norm_num [besselTerm,z,Nat.factorial_succ]
  have hw2 : (0.52:ℝ) ≤ w 2 := by
    have h : (0.52:ℚ) ≤ KAM.III.Profile.Certificate.weightLower 2 := by decide +kernel
    have h' : ((0.52:ℚ):ℝ) ≤ (KAM.III.Profile.Certificate.weightLower 2:ℝ) := Rat.cast_le.mpr h
    norm_num at h' ⊢
    exact h'.trans (KAM.III.Profile.Certificate.weight_lower_sound 2)
  have hf : Summable f := by
    simpa only [f,bessel_norm hz hz'] using phaseScore_summable (cosinePhase z) 1
  have hs := hf.sum_le_tsum ({0,1,2}:Finset ℤ) (fun j _ =>
    mul_nonneg (weight_nonneg j) (besselJ_nonneg hz hz' _))
  change 7.14 < B 1 (cosinePhase z)
  rw [cosine_score_bessel hz hz']
  apply lt_of_lt_of_le _ hs
  norm_num [f,Finset.sum_insert]
  have hznum : (9/20:ℝ) = z := by norm_num [z]
  rw [hznum]
  change (357/50:ℝ) < w 0*besselJ 1 z+(W*besselJ 0 z+w 2*besselJ 1 z)
  have h0' := mul_le_mul peak_interval.1.le h0 (by norm_num) (weight_nonneg 1)
  have h1' := mul_le_mul w0_bounds.1 h1 (by norm_num) (weight_nonneg 0)
  have h2' := mul_le_mul hw2 h1 (by norm_num) (weight_nonneg 2)
  have hd : (357/50:ℝ) < 2.60*0.2193+(6.8541*0.949375+0.52*0.2193) := by norm_num
  exact hd.trans_le (add_le_add h1' (add_le_add h0' h2'))

theorem cosine_sample_gt_seven : (7:ℝ) < B 1 (cosinePhase 0.45) := by
  exact (by norm_num : (7:ℝ) < 7.14).trans cosine_sample_gt_714

theorem phaseScore_missing_neighbor (p : Phase) (b : ℤ)
    (hz : unitCoeff (phaseExp p) (0-b) = 0) : B b p < 7 := by
  let a : ℤ → ℝ := fun j => ‖unitCoeff (phaseExp p) (j-b)‖
  let f : ℤ → ℝ := fun j => w j*a j
  have hzero : f 0 = 0 := by simp only [f,a,hz,norm_zero,mul_zero]
  have hf : Summable f := phaseScore_summable p b
  change (∑' j, f j) < 7
  refine lt_of_le_of_lt (show (∑' j, f j) ≤ (6.99:ℝ) from hf.tsum_le_of_sum_le ?_) (by norm_num)
  intro S
  let T := S.erase 0
  have hT : 0 ∉ T := Finset.notMem_erase _ _
  have he : ∑ j ∈ S, f j = ∑ j ∈ T, f j := by
    by_cases hs : (0:ℤ) ∈ S
    · rw [← Finset.sum_erase_add (s:=S) (f:=f) hs,hzero,add_zero]
    · dsimp [T]
      rw [Finset.erase_eq_of_notMem hs]
  let U := T.erase 1
  have hU : 1 ∉ U := Finset.notMem_erase _ _
  have hU0 : 0 ∉ U := fun h => hT (Finset.mem_of_mem_erase h)
  have hU' : 1 ∉ insert 0 U := by simp [hU]
  have hUbound := off_peak_energy (insert 0 U) hU'
  rw [Finset.sum_insert hU0] at hUbound
  have hTbound : (∑ j ∈ T, (w j)^2) ≤ W^2 + ∑ j ∈ U, (w j)^2 := by
    by_cases ht : (1:ℤ) ∈ T
    · rw [← Finset.sum_erase_add (s:=T) (f:=fun j => (w j)^2) ht,add_comm]
      rfl
    · rw [show U=T from Finset.erase_eq_of_notMem ht]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hsqW := pow_le_pow_left₀ (weight_nonneg 1) peak_interval.2.le 2
  change W^2 ≤ _ at hsqW
  have hsq0 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.60) w0_bounds.1 2
  have hsq : (∑ j ∈ T, (w j)^2) ≤ (6.99:ℝ)^2 := by linarith only [hUbound,hTbound,hsqW,hsq0]
  rw [he]
  apply le_of_sq_le_sq _ (by norm_num)
  have haenergy : (∑ j ∈ T, (a j)^2) ≤ 1 := phase_energy p b T
  have hbnd := mul_le_mul hsq haenergy (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg (6.99:ℝ))
  exact (Finset.sum_mul_sq_le_sq_mul_sq T w a).trans (by simpa only [mul_one] using hbnd)

theorem varArray_one_coeff_dvd (f : VarFreq 1) (a : Fin 1 → ℂ) (k : ℤ)
    (hn : unitCoeff (phaseExp (varArray f a)) k ≠ 0) : (f.q 0:ℤ) ∣ k := by
  let q := f.q 0
  let y : ℝ := 1/q
  have hq : 0 < q := f.pos 0
  have hp : Function.Periodic (phaseExp (varArray f a)) y := by
    intro x
    unfold phaseExp Phase.val
    rw [varArray_eval,varArray_eval,Fin.sum_univ_one,Fin.sum_univ_one,Complex.ofReal_add,
      wave_translate,wave_translate]
    have hpos : wave (q:ℤ) y = 1 := (KAM.III.History.wave_one_div_iff hq _).2 dvd_rfl
    have hneg : wave (-(q:ℤ)) y = 1 := (KAM.III.History.wave_one_div_iff hq _).2 (dvd_neg.mpr dvd_rfl)
    change Complex.exp ((((a 0* (wave (q:ℤ) x*wave (q:ℤ) y) +
      conj (a 0)*(wave (-(q:ℤ)) x*wave (-(q:ℤ)) y)).re:ℝ):ℂ)*Complex.I) = _
    rw [hpos,hneg,mul_one,mul_one]
  have he := phase_translation_coeff (phase_exp_periodic (varArray f a)) y k
  rw [show (fun x => phaseExp (varArray f a) (x+y)) = phaseExp (varArray f a) from funext hp] at he
  have hw : wave k y = 1 := mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm)
  exact (KAM.III.History.wave_one_div_iff hq k).1 hw

theorem Zsharp_one_eq_Zd_one : Zsharp 1 = Zd 1 := by
  refine le_antisymm (csSup_le (Zsharp_candidates_nonempty 1) ?_) (Zd_le_Zsharp 1)
  rintro _ ⟨b,p,hp,rfl⟩
  obtain ⟨f,a,rfl⟩ := varArray_exists hp
  by_cases h : f.q 0 ≤ 1
  · exact B_le_Zd (varArray_degree f a (fun i _ => by
      have hi : i=0 := Subsingleton.elim _ _
      simpa only [hi] using h)) b
  have hnot : ¬ (f.q 0:ℤ) ∣ 1 := by
    intro hd
    have hd' : (f.q 0) ∣ 1 := by exact_mod_cast hd
    exact h (Nat.le_of_dvd (by decide) hd')
  have hupper : B b (varArray f a) < 7 := by
    by_cases hn : unitCoeff (phaseExp (varArray f a)) (1-b) = 0
    · refine (phaseScore_head_cap _ _ (a:=0) (c:=1) (by norm_num) (by norm_num) ?_ ?_).trans_lt (by norm_num)
      · norm_num
        exact weight_nonneg 1
      · simp [hn]
    · apply phaseScore_missing_neighbor
      by_contra hn₀
      have h₁ := varArray_one_coeff_dvd f a (1-b) hn
      have h₀ := varArray_one_coeff_dvd f a (0-b) hn₀
      exact hnot (by simpa using dvd_sub h₁ h₀)
  exact hupper.le.trans (cosine_sample_gt_seven.le.trans (B_le_Zd (degree_cosinePhase _) 1))

end KAM.Supplement
