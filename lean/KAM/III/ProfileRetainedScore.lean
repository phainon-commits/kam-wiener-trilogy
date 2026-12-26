import KAM.III.ProfileHigherRows

/-! Uniform truncation loss for every shifted profile. -/
noncomputable section
namespace KAM.III.Profile
open Finset

theorem retained_profile_score (p : Phase) (b : ℤ) {H : ℕ} (hH : 0 < H) :
    B b p-4/(H:ℝ) ≤ ∑ j ∈ Icc (-(H:ℤ)) (H:ℤ),
      w j*‖unitCoeff (phaseExp p) (j-b)‖ := by
  let S := Icc (-(H:ℤ)) (H:ℤ)
  let f (j : ℤ) := w j*‖unitCoeff (phaseExp p) (j-b)‖
  let F (j : ℤ) := if j ∈ S then f j else 0
  let G (j : ℤ) := if j ∈ S then 0 else f j
  let g (n : ℕ) := (((H:ℝ)+(n:ℝ))^2)⁻¹
  have hH₀ : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have hH₁ : 1 ≤ (H:ℝ) := Nat.one_le_cast.mpr hH
  have hnn (j) : 0 ≤ f j := mul_nonneg (weight_nonneg _) (norm_nonneg _)
  have hmajor (j) : f j ≤ w j := (mul_le_mul_of_nonneg_left
    (coeff_bound (fun x => (phaseExp_norm p x).le) (j-b)) (weight_nonneg j)).trans_eq (mul_one _)
  have hF : Summable F := summable_of_ne_finset_zero (s:=S) (fun j hj => if_neg hj)
  have hG : Summable G := weight_summable.of_nonneg_of_le
    (fun j => by unfold G; split <;> simp [hnn j])
    (fun j => by unfold G; split; exact weight_nonneg _; exact hmajor j)
  have hgs : Summable g := by
    apply half_integer_majorant_summable.of_nonneg_of_le (fun n : ℕ => inv_nonneg.mpr (sq_nonneg _))
    intro n
    change (((H:ℝ)+(n:ℝ))^2)⁻¹ ≤ (((1/2:ℝ)+(n:ℝ))^2)⁻¹
    have hBase : 0 < (1/2:ℝ)+(n:ℝ) := by positivity
    exact inv_anti₀ (sq_pos_of_pos hBase)
      (pow_le_pow_left₀ hBase.le (by linarith only [hH₁]) 2)
  have hB : B b p = (∑ j ∈ S, f j)+(∑' j, G j) := by
    have hh (j : ℤ) : f j = F j+G j := by
      by_cases hj : j ∈ S <;> simp [F,G,hj]
    have hsum : (∑' j, F j) = ∑ j ∈ S, f j := by
      rw [tsum_eq_sum (s:=S) (fun j hj => show F j = 0 from if_neg hj)]
      exact sum_congr rfl (fun j hj => if_pos hj)
    change ∑' j, f j = _
    calc
      _ = ∑' j, (F j+G j) := tsum_congr hh
      _ = (∑' j, F j)+(∑' j, G j) := Summable.tsum_add hF hG
      _ = _ := by rw [hsum]
  let U (n : ℕ) := G (n:ℤ)
  let V (n : ℕ) := G (-((n:ℤ)+1))
  have hU : Summable U := hG.comp_injective Nat.cast_injective
  have hV : Summable V := hG.comp_injective (fun _ _ h => by simpa using h)
  have hU₀ (n : ℕ) (hn : n ∈ range (H+1)) : U n=0 := by
    have ht : n≤H := Nat.le_of_lt_succ (mem_range.mp hn)
    exact if_pos (mem_Icc.mpr ⟨by omega,by exact_mod_cast ht⟩)
  have hV₀ (n : ℕ) (hn : n ∈ range H) : V n=0 := by
    have ht : n+1≤H := Nat.succ_le_of_lt (mem_range.mp hn)
    exact if_pos (mem_Icc.mpr ⟨by omega,by omega⟩)
  have hUp (n : ℕ) : U (n+(H+1)) ≤ g n := by
    have hW := weight_interval_upper (((n+(H+1):ℕ):ℤ)) (show 0 < (H:ℝ)+(n:ℝ) by positivity)
      (by
        push_cast
        have hl := golden_bounds.2
        rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])]
        linarith)
    have hu : U (n+(H+1)) ≤ w ((n+(H+1):ℕ):ℤ) := by
      unfold U G
      split
      · exact weight_nonneg _
      · exact hmajor _
    exact hu.trans hW
  have hVp (n : ℕ) : V (n+H) ≤ g n := by
    have hW := weight_interval_upper (-(((n+H:ℕ):ℤ)+1)) (show 0 < (H:ℝ)+(n:ℝ) by positivity)
      (by
        push_cast
        have hl := golden_bounds.1
        rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) n])]
        linarith)
    have hv : V (n+H) ≤ w (-(((n+H:ℕ):ℤ)+1)) := by
      unfold V G
      split
      · exact weight_nonneg _
      · exact hmajor _
    exact hv.trans hW
  have hGsum : (∑' j, G j) ≤ 4/(H:ℝ) := by
    rw [tsum_of_nat_of_neg_add_one hU hV,← hU.sum_add_tsum_nat_add (H+1),
      ← hV.sum_add_tsum_nat_add H,Finset.sum_eq_zero hU₀,Finset.sum_eq_zero hV₀,zero_add,zero_add]
    have hu := ((summable_nat_add_iff (H+1)).2 hU).tsum_le_tsum hUp hgs
    have hv := ((summable_nat_add_iff H).2 hV).tsum_le_tsum hVp hgs
    have hg : (∑' n, g n) ≤ 2/(H:ℝ) := by
      have hh : (∑' n, g n) ≤ ((H:ℝ)^2)⁻¹+(H:ℝ)⁻¹ := harmonic_quadratic hH₀
      have hs : ((H:ℝ)^2)⁻¹ ≤ (H:ℝ)⁻¹ := by
        rw [← inv_pow,pow_two]
        exact mul_le_mul_of_le_one_right (inv_nonneg.mpr hH₀.le)
          (inv_le_one_of_one_le₀ hH₁)
      rw [div_eq_mul_inv]
      linarith only [hh,hs]
    rw [show (4:ℝ)/(H:ℝ)=2/H+2/H by ring]
    exact add_le_add (hu.trans hg) (hv.trans hg)
  rw [hB]
  change (∑ j ∈ S, f j)+(∑' j, G j)-4/(H:ℝ) ≤ ∑ j ∈ S, f j
  linarith only [hGsum]

end KAM.III.Profile
