import KAM.Supplement.VarNumericWeights
import KAM.III.ProfileEnergy

/-! Weighted Cauchy–Schwarz with one coefficient separated from the rest. -/
noncomputable section
namespace KAM.Supplement

open KAM.III.Profile

theorem phaseScore_summable (p : Phase) (b : ℤ) :
    Summable (fun j : ℤ => w j * ‖unitCoeff (phaseExp p) (j-b)‖) := by
  apply weight_summable.of_nonneg_of_le
  · exact fun j => mul_nonneg (weight_nonneg j) (norm_nonneg _)
  · intro j
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (coeff_bound (fun x => (phaseExp_norm p x).le) _) (weight_nonneg j)

theorem coeffScore_summable (a : ℤ → ℂ)
    (ha : ∀ T : Finset ℤ, ∑ j ∈ T, ‖a j‖^2 ≤ 1) :
    Summable (fun j => w j*‖a j‖) := by
  apply weight_summable.of_nonneg_of_le
  · exact fun j => mul_nonneg (weight_nonneg j) (norm_nonneg _)
  · intro j
    have hj : ‖a j‖^2 ≤ 1 := by simpa using ha {j}
    have h : ‖a j‖ ≤ 1 := by nlinarith only [hj,sq_nonneg (‖a j‖-1)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (weight_nonneg j)

theorem coeffScore_head (F : ℤ → ℂ)
    (hF : ∀ T : Finset ℤ, ∑ j ∈ T, ‖F j‖^2 ≤ 1) :
    let u := ‖F 1‖
    (∑' j, w j*‖F j‖) ≤ W*u + 2.75*Real.sqrt (1-u^2) := by
  let a : ℤ → ℝ := fun j => ‖F j‖
  let f : ℤ → ℝ := fun j => w j*a j
  let g : ℤ → ℝ := fun j => if j=1 then 0 else f j
  let h : ℤ → ℝ := fun j => if j=1 then 0 else (w j)^2
  have hf : Summable f := coeffScore_summable F hF
  have hnon (j : ℤ) : 0 ≤ f j := mul_nonneg (weight_nonneg _) (norm_nonneg _)
  have hg : Summable g := hf.of_nonneg_of_le (fun j => by
    dsimp only [g]
    split_ifs
    · exact le_rfl
    · exact hnon j) (fun j => by
    dsimp only [g]
    split_ifs
    · exact hnon j
    · exact le_rfl)
  have hh : Summable h := weightSquare_summable.of_nonneg_of_le (fun j => by
    dsimp only [h]
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _) (fun j => by
    dsimp only [h]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl)
  have ha1 (j : ℤ) : (a j)^2 ≤ 1 := by simpa [a] using hF {j}
  have hrem : 0 ≤ 1-(a 1)^2 := sub_nonneg.mpr
    (ha1 1)
  change (∑' j, f j) ≤ _
  rw [show (∑' j, f j) = W*a 1 + ∑' j, g j from hf.tsum_eq_add_tsum_ite 1]
  refine add_le_add le_rfl ?_
  apply hg.tsum_le_of_sum_le
  intro S
  let T := S.erase 1
  have hT : 1 ∉ T := Finset.notMem_erase _ _
  have he : (∑ j ∈ S, g j) = ∑ j ∈ T, w j*a j := by
    by_cases hk : 1 ∈ S
    · rw [← Finset.sum_erase_add (s:=S) (f:=g) hk]
      simp only [g, if_pos rfl, add_zero]
      exact Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
    · dsimp [T]
      rw [Finset.erase_eq_of_notMem hk]
      exact Finset.sum_congr rfl fun j hj => if_neg (fun he : j=1 => hk (he ▸ hj))
  have hsq : (∑ j ∈ T, (w j)^2) ≤ (2.75:ℝ)^2 := by
    calc
      _ = ∑ j ∈ T, h j := Finset.sum_congr rfl fun j hj =>
        (if_neg (Finset.mem_erase.mp hj).1).symm
      _ ≤ ∑' j, h j := hh.sum_le_tsum T (fun j _ => by
        dsimp only [h]
        split_ifs <;> positivity)
      _ ≤ _ := offPeakSquare_lt.le
  have ha : ∑ j ∈ T, (a j)^2 ≤ 1-(a 1)^2 := by
    have hp := hF (insert 1 T)
    change ∑ j ∈ insert 1 T, (a j)^2 ≤ 1 at hp
    rw [Finset.sum_insert hT] at hp
    linarith only [hp]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq T w a
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ _ := hCS
    _ ≤ (2.75:ℝ)^2*(1-(a 1)^2) :=
      mul_le_mul hsq ha (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow,Real.sq_sqrt hrem]

theorem coeffScore_finite_head (F : ℤ → ℂ)
    (hF : ∀ T : Finset ℤ, ∑ j ∈ T, ‖F j‖^2 ≤ 1) (T : Finset ℤ) :
    let u := ‖F 1‖
    (∑ j ∈ T, w j*‖F j‖) ≤ W*u+2.75*Real.sqrt (1-u^2) :=
  ((coeffScore_summable F hF).sum_le_tsum T (fun j _ =>
    mul_nonneg (weight_nonneg j) (norm_nonneg _))).trans (coeffScore_head F hF)

theorem phaseScore_head (p : Phase) (b : ℤ) :
    let u := ‖unitCoeff (phaseExp p) (1-b)‖
    B b p ≤ W*u+2.75*Real.sqrt (1-u^2) :=
  coeffScore_head (fun j => unitCoeff (phaseExp p) (j-b)) (phase_energy p b)

theorem phaseScore_head_cap (p : Phase) (b : ℤ) {a c : ℝ}
    (hc : 0 < c) (hac : a^2+c^2=1) (hm : 2.75*a ≤ W*c)
    (hu : ‖unitCoeff (phaseExp p) (1-b)‖ ≤ a) :
    B b p ≤ W*a+2.75*c := by
  let u := ‖unitCoeff (phaseExp p) (1-b)‖
  let v := Real.sqrt (1-u^2)
  have hu0 : 0 ≤ u := norm_nonneg _
  have hu1 : u ≤ 1 := coeff_bound (fun x => (phaseExp_norm p x).le) _
  have hv : u^2+v^2=1 := by
    unfold v
    rw [Real.sq_sqrt (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hu0 hu1 2))]
    ring
  have hlin : a*u+c*v ≤ 1 := by nlinarith only [sq_nonneg (a-u),sq_nonneg (c-v),hac,hv]
  have hgap : 0 ≤ a-u := sub_nonneg.mpr hu
  have ha' : c*(v-c) ≤ a*(a-u) := by nlinarith only [hlin,hac]
  have hb := mul_le_mul_of_nonneg_left ha' (by norm_num : (0:ℝ) ≤ 2.75)
  have hb' := mul_le_mul_of_nonneg_right hm hgap
  have hbound : W*u+2.75*v ≤ W*a+2.75*c := by
    apply le_of_mul_le_mul_left _ hc
    nlinarith only [hb,hb']
  exact (phaseScore_head p b).trans hbound

end KAM.Supplement
