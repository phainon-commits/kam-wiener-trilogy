import KAM.III.ProfileFinite
import KAM.III.ProfileOnset
import KAM.III.ProfileTaylor

/-! Uniform localization of the onset problem using the elementary weight bounds. -/
noncomputable section
namespace KAM.III.Profile

theorem B_energy (p : Phase) (b : ℤ) : (B b p)^2 ≤ W^2+8.3 := by
  let f := fun j : ℤ => ‖unitCoeff (phaseExp p) (j-b)‖
  have hn : 0 ≤ W^2+8.3 := by positivity
  have hdom (j : ℤ) : w j*f j ≤ w j := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (coeff_bound (f:=phaseExp p) (fun x => (phaseExp_norm p x).le) (j-b)) (weight_nonneg j)
  have hB : Summable (fun j => w j*f j) :=
    weight_summable.of_nonneg_of_le (fun j => mul_nonneg (weight_nonneg _) (norm_nonneg _)) hdom
  have hsum : (∑' j, w j*f j) ≤ Real.sqrt (W^2+8.3) := by
    apply hB.tsum_le_of_sum_le
    intro S
    have hC := Finset.sum_mul_sq_le_sq_mul_sq S w f
    have hu : ∑ j ∈ S, w j^2 ≤ W^2+8.3 := by
      have h := off_peak_energy (S.erase 1) (Finset.notMem_erase _ _)
      by_cases hs : 1 ∈ S
      · rw [← Finset.sum_erase_add (s:=S) (f:=fun j => w j^2) hs]
        change _ + W^2 ≤ _
        linarith only [h]
      · rw [Finset.erase_eq_of_notMem hs] at h
        linarith only [h,sq_nonneg W]
    have hv : ∑ j ∈ S, f j^2 ≤ 1 := phase_energy p b S
    have hh := (mul_le_mul hu hv (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hn)
    exact (Real.le_sqrt (Finset.sum_nonneg (fun j _ => mul_nonneg (weight_nonneg j) (norm_nonneg _))) hn).2
      (hC.trans (by simpa only [mul_one] using hh))
  have hh := pow_le_pow_left₀ (B_nonneg b p) hsum 2
  rwa [Real.sq_sqrt hn] at hh

theorem initialSlope_lower : (1.55:ℝ) ≤ initialSlope := by
  have hW : (2.60:ℝ) ≤ w 0 := w0_bounds.1
  have hd : 0 < 2-golden := by linarith [golden_tight.2]
  have hs : 2-golden ≤ 1.382 := by linarith [golden_tight.1]
  have h₂ : (0.5:ℝ) ≤ w 2 := by
    unfold w
    rw [Int.cast_ofNat]
    refine (show (0.5:ℝ) ≤ ((1.382:ℝ)^2)⁻¹ by norm_num).trans ?_
    exact inv_anti₀ (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le hs 2)
  unfold initialSlope
  linarith

theorem localized_onset {T : ℝ} (hT : 0 < T) (hTc : T ≤ onset) (b : ℤ) (p : Phase)
    (hobj : W ≤ objective T b p) : b = 1 ∧ p.cost < 1/2 := by
  have hW : 0 < W := (by norm_num : 0 < (6.85:ℝ)).trans_le peak_lower
  have hcap := feasible_cap hT b p hobj
  have hB : W ≤ B b p := hobj.trans ((mul_le_mul_of_nonneg_right
    (penalty_le_one hT p.cost_nonneg) (B_nonneg _ _)).trans_eq (one_mul _))
  have ha : initialSlope ≤ (2*Real.pi/T)*W := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hT).2
    rw [mul_comm initialSlope T]
    exact (le_div_iff₀ initialSlope_pos).1 hTc
  have hcost : p.cost < (1/2:ℝ) := by
    by_contra hneg
    have hz : (1/2:ℝ) ≤ p.cost := le_of_not_gt hneg
    have hz' : 2*Real.pi*p.cost/T ≤ 1 := by
      apply (div_le_one₀ hT).2
      rw [mul_comm (2*Real.pi) p.cost]
      exact (le_div_iff₀ (by positivity : (0:ℝ) < 2*Real.pi)).1 hcap
    rw [objective,penalty,max_eq_left (sub_nonneg.mpr hz')] at hobj
    have hA : initialSlope/2 ≤ (2*Real.pi*p.cost/T)*B b p := by
      calc
        _ ≤ p.cost*((2*Real.pi/T)*W) := by
          have hh := mul_le_mul hz ha initialSlope_pos.le p.cost_nonneg
          linarith only [hh]
        _ ≤ p.cost*((2*Real.pi/T)*B b p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by positivity)) p.cost_nonneg
        _ = _ := by ring
    have hΔ : (1.55:ℝ)/2 ≤ B b p-W := by linarith only [hA,hobj,initialSlope_lower]
    have hsumB : 2*W ≤ B b p+W := by linarith only [hB]
    have hmul := mul_le_mul hΔ hsumB (show 0 ≤ 2*W by positivity)
      (sub_nonneg.mpr hB)
    nlinarith only [hmul,B_energy p b,peak_lower]
  refine ⟨?_,hcost⟩
  rcases shift_restriction p b hB with hb|hb
  · exact hb
  · have hi : |(b:ℝ)-1| < 1 := by linarith only [hb,hcost]
    have hi' : |b-1| < (1:ℤ) := by exact_mod_cast hi
    have hz : |b-1| = 0 := le_antisymm (by omega) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hz)

end KAM.III.Profile
