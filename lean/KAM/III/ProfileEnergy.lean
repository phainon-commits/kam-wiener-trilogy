import KAM.III.ProfileWeights
import KAM.III.ProfileDual
import Mathlib.Analysis.Fourier.AddCircle

/-! Nonleading coefficient energy and a quantitative bound on the leading row. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip KAM.II.Packet MeasureTheory Set

theorem coeff_as_Fourier (f : ℝ → ℂ) (j : ℤ) :
    unitCoeff f j = fourierCoeffOn (a:=0) (b:=1) zero_lt_one f j := by
  rw [fourierCoeffOn_eq_integral]
  norm_num
  unfold unitCoeff
  apply intervalIntegral.integral_congr
  intro x _
  have hw : wave j x = Complex.exp (2*(Real.pi:ℂ)*Complex.I*(j:ℂ)*(x:ℂ)) := by
    rw [wave,mode]
    congr 1
    push_cast
    ring
  dsimp only
  rw [← hw,wave_conjugate,mul_comm (f x)]

theorem phase_energy (p : Phase) (b : ℤ) (S : Finset ℤ) :
    ∑ j ∈ S, ‖unitCoeff (phaseExp p) (j-b)‖^2 ≤ 1 := by
  have hc : Continuous (phaseExp p) := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp p.continuous).mul continuous_const)
  let : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hL : MemLp (phaseExp p) 2 (volume.restrict (Ioc (0:ℝ) 1)) :=
    MemLp.of_bound hc.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (phaseExp_norm p x).le)
  have he := hasSum_sq_fourierCoeffOn zero_lt_one hL
  have hi := he.summable.sum_le_tsum (S.image (fun j => j-b)) (fun _ _ => sq_nonneg _)
  rw [he.tsum_eq,Finset.sum_image (fun (i : ℤ) _ j _ (hij : i-b=j-b) => by omega)] at hi
  simpa [← coeff_as_Fourier,phaseExp_norm] using hi

theorem w0_bounds : (2.60:ℝ) ≤ w 0 ∧ w 0 ≤ 2.62 := by
  obtain ⟨h₀,h₁⟩ := golden_tight
  have a : (0:ℝ) < golden := by linarith
  have hd : w 0 = (golden^2)⁻¹ := by simp [w]
  rw [hd]
  constructor
  · refine (show (2.60:ℝ) ≤ ((0.619:ℝ)^2)⁻¹ by norm_num).trans ?_
    exact inv_anti₀ (sq_pos_of_pos a) (pow_le_pow_left₀ a.le h₁.le 2)
  · refine (inv_anti₀ (by norm_num : (0:ℝ) < (0.618:ℝ)^2)
      (pow_le_pow_left₀ (by norm_num) h₀.le 2)).trans ?_
    norm_num

theorem peak_lower : (6.85:ℝ) ≤ W := by
  obtain ⟨h₀,h₁⟩ := golden_tight
  have ha : 0 < 1-golden := by linarith
  have hd : 1-golden ≤ 0.382 := by linarith
  unfold W w
  rw [Int.cast_one]
  refine (show (6.85:ℝ) ≤ ((0.382:ℝ)^2)⁻¹ by norm_num).trans ?_
  exact inv_anti₀ (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hd 2)

theorem small_weights {j : ℤ} (h₀ : j ≠ 0) (h₁ : j ≠ 1) : w j ≤ 0.525 := by
  obtain ⟨hτ,hτ'⟩ := golden_tight
  have hD : (1.381:ℝ) ≤ |(j:ℝ)-golden| := by
    rcases (show j ≤ -1 ∨ 2 ≤ j by omega) with h|h
    · have hj : (j:ℝ) ≤ -1 := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith : (j:ℝ)-golden ≤ 0)]
      linarith
    · have hj : (2:ℝ) ≤ j := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith : 0 ≤ (j:ℝ)-golden)]
      linarith
  exact (weight_interval_upper j (by norm_num) hD).trans (by norm_num)

theorem off_peak_energy (S : Finset ℤ) (hS : 1 ∉ S) :
    ∑ j ∈ S, (w j)^2 ≤ 8.3 := by
  let T := S.erase 0
  have h0 : 0 ∉ T := Finset.notMem_erase _ _
  have h1 : 1 ∉ T := fun hj => hS (Finset.mem_of_mem_erase hj)
  have hsum := weight_summable.sum_le_tsum (insert 1 (insert 0 T))
    (fun j _ => weight_nonneg j)
  rw [Finset.sum_insert (by simp [h1]),Finset.sum_insert h0] at hsum
  have hmass : ∑ j ∈ T, w j ≤ 2.55 := by
    change w 1 + (w 0 + ∑ j ∈ T, w j) ≤ mass at hsum
    have hpeak : (6.85:ℝ) ≤ w 1 := peak_lower
    linarith only [hsum,mass_lt,w0_bounds.1,hpeak]
  have htail : ∑ j ∈ T, (w j)^2 ≤ (0.525:ℝ)*2.55 := by
    calc
      _ ≤ ∑ j ∈ T, (0.525:ℝ)*w j := Finset.sum_le_sum fun j hj => by
        have hj₀ := (Finset.mem_erase.mp hj).1
        have hj₁ : j ≠ 1 := fun he => h1 (he ▸ hj)
        simpa only [pow_two] using
          mul_le_mul_of_nonneg_right (small_weights hj₀ hj₁) (weight_nonneg j)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hmass (by norm_num)
  have h0sq : (w 0)^2 ≤ (2.62:ℝ)^2 :=
    pow_le_pow_left₀ (weight_nonneg 0) w0_bounds.2 2
  by_cases hs : 0 ∈ S
  · rw [← Finset.sum_erase_add (s:=S) (f:=fun j => (w j)^2) hs]
    change ∑ j ∈ T, (w j)^2 + (w 0)^2 ≤ 8.3
    nlinarith only [htail,h0sq]
  · dsimp [T] at htail
    rw [Finset.erase_eq_of_notMem hs] at htail
    linarith only [htail]

theorem leading_coefficient (p : Phase) (b : ℤ) (hB : W ≤ B b p) :
    1/2 < ‖unitCoeff (phaseExp p) (1-b)‖ := by
  let f := fun j : ℤ => ‖unitCoeff (phaseExp p) (j-b)‖
  let g := fun j : ℤ => if j=1 then 0 else w j*f j
  have hdom (j : ℤ) : w j*f j ≤ w j := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (coeff_bound (f:=phaseExp p) (fun x => (phaseExp_norm p x).le) (j-b)) (weight_nonneg j)
  have hS := weight_summable.of_nonneg_of_le
    (fun j => mul_nonneg (weight_nonneg j) (norm_nonneg _)) hdom
  have hnonneg (j : ℤ) : 0 ≤ g j := by
    unfold g
    split
    · exact le_rfl
    · exact mul_nonneg (weight_nonneg _) (norm_nonneg _)
  have hG : Summable g := weight_summable.of_nonneg_of_le hnonneg (fun j => by
    unfold g; split
    · exact weight_nonneg _
    · exact hdom _)
  have htail : (∑' j, g j) ≤ 3 := by
    apply hG.tsum_le_of_sum_le
    intro S
    let T := S.erase 1
    have hT : 1 ∉ T := Finset.notMem_erase _ _
    have he : ∑ j ∈ S, g j = ∑ j ∈ T, w j*f j := by
      have hg : ∑ j ∈ T, g j = ∑ j ∈ T, w j*f j :=
        Finset.sum_congr rfl (fun j hj => if_neg (Finset.mem_erase.mp hj).1)
      by_cases hs : 1 ∈ S
      · rw [← Finset.sum_erase_add (s:=S) (f:=g) hs]
        simpa only [g,if_pos rfl,add_zero] using hg
      · dsimp [T] at hg
        rw [Finset.erase_eq_of_notMem hs] at hg
        change ∑ j ∈ S, g j = ∑ j ∈ S.erase 1, w j*f j
        rwa [Finset.erase_eq_of_notMem hs]
    rw [he]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq T w f
    have he := off_peak_energy T hT
    have hF := phase_energy p b T
    have hf : (∑ j ∈ T, f j^2) ≤ 1 := hF
    refine le_of_sq_le_sq (hCS.trans ?_) (by norm_num)
    exact (mul_le_mul he hf (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hsplit : B b p = W*f 1 + ∑' j, g j := by
    exact hS.tsum_eq_add_tsum_ite 1
  change 1/2 < f 1
  by_contra hn
  have hb := mul_le_mul_of_nonneg_left (le_of_not_gt hn) (weight_nonneg 1)
  rw [hsplit] at hB
  change W*f 1 ≤ W*(1/2) at hb
  linarith only [hB,hb,htail,peak_lower]

end KAM.III.Profile
