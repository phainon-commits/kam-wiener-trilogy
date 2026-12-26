import KAM.III.ProfileTail
import KAM.III.ProfileDualMax

/-! Factoring the dominant term in a maximizing dual series. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip
open scoped ComplexConjugate

def normalized (u : Seq) (j : ℤ) : ℂ := if j=0 then 0 else u (j+1)/u 1

theorem dominant_ne {u : Seq} (hu : ∀ j, ‖u j‖ = w j) : u 1 ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [hu 1]
  exact ne_of_gt ((by norm_num : 0 < (6.85:ℝ)).trans_le peak_lower)

theorem normalized_norm {u : Seq} (hu : ∀ j, ‖u j‖ = w j) (j : ℤ) :
    ‖normalized u j‖ = (if j=0 then 0 else w (j+1))/W := by
  unfold normalized
  split
  · simp
  · rw [norm_div,hu,hu,W]

theorem normalized_mem {u : Seq} (hu : ∀ j, ‖u j‖ = w j) : Mem 0 (normalized u) := by
  have ha : Summable (fun j : ℤ => w (j+1)) :=
    weight_summable.comp_injective (fun (i j : ℤ) (h : i+1=j+1) => by omega)
  have hs := ha.div_const W
  have hW : 0 ≤ W := weight_nonneg _
  have he : Summable (fun j => ‖normalized u j‖) := by
    refine hs.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
    rw [normalized_norm hu]
    apply div_le_div_of_nonneg_right _ hW
    split
    · exact weight_nonneg _
    · exact le_rfl
  change Summable (fun j => weight 0 j*‖normalized u j‖)
  simpa [weight] using he

theorem normalized_size {u : Seq} (hu : ∀ j, ‖u j‖ = w j) :
    size 0 (normalized u) ≤ 0.8 := by
  rw [← l1_eq_size]
  simp_rw [normalized_norm hu]
  rw [tsum_div_const]
  have he : ∑' j : ℤ, (if j=0 then 0 else w (j+1)) = mass-W := by
    let e : ℤ ≃ ℤ := Equiv.addRight 1
    have h (j : ℤ) : (if j=0 then 0 else w (j+1)) =
        (if e j=1 then 0 else w (e j)) := by
      change (if j=0 then 0 else w (j+1)) = (if j+1=1 then 0 else w (j+1))
      by_cases he : j=0
      · simp [he]
      · rw [if_neg he,if_neg (by omega : j+1 ≠ 1)]
    simp_rw [h]
    rw [e.tsum_eq (fun j => if j=1 then 0 else w j)]
    have ht := weight_summable.tsum_eq_add_tsum_ite 1
    change mass = W + ∑' j : ℤ, _ at ht
    linarith
  rw [he]
  have hW : 0 < W := (by norm_num : 0 < (6.85:ℝ)).trans_le peak_lower
  apply (div_le_iff₀ hW).2
  linarith only [mass_lt,peak_lower]

theorem normalized_decay {u : Seq} (hu : ∀ j, ‖u j‖ = w j) (j : ℤ) :
    |(j:ℝ)|^2 * ‖normalized u j‖ ≤ 4/W := by
  have hW : 0 < W := (by norm_num : 0 < (6.85:ℝ)).trans_le peak_lower
  by_cases h : j=0
  · simpa [normalized,h] using div_nonneg (by norm_num : (0:ℝ) ≤ 4) hW.le
  rw [normalized_norm hu,if_neg h,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hW.le
  have hj : |(j:ℝ)| ≤ 2*|((j+1:ℤ):ℝ)-golden| := by
    obtain ⟨hτ,hτ'⟩ := golden_tight
    push_cast
    rcases (show j ≤ -1 ∨ 1 ≤ j by omega) with h|h
    · have hj : (j:ℝ) ≤ -1 := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith : (j:ℝ) ≤ 0),
        abs_of_nonpos (by linarith : (j:ℝ)+1-golden ≤ 0)]
      linarith
    · have hj : (1:ℝ) ≤ j := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith : 0 ≤ (j:ℝ)),
        abs_of_nonneg (by linarith : 0 ≤ (j:ℝ)+1-golden)]
      linarith
  have hp := pow_le_pow_left₀ (abs_nonneg _) hj 2
  rw [mul_pow,sq_abs] at hp
  have hd : 0 < |((j+1:ℤ):ℝ)-golden| := by
    have hji : (j:ℝ) ≠ 0 := by exact_mod_cast h
    have hh := abs_pos.mpr hji
    linarith only [hj,hh]
  unfold w
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hd))).2
  norm_num at hp ⊢
  exact hp

theorem eval_normalized {u : Seq} (hu : ∀ j, ‖u j‖ = w j) (x : ℝ) :
    eval u x = u 1 * wave 1 x * (1 + eval (normalized u) x) := by
  let e : ℤ ≃ ℤ := Equiv.addRight 1
  have hu' := dominant_ne hu
  have hnorm := normalized_mem hu
  have h0 : (∑' j, (if j=0 then 1 else normalized u j*wave j x)) =
      1 + eval (normalized u) x := by
    have hs := (hnorm.terms (z:=x) (by simp)).of_norm
    have h (j : ℤ) : (if j=0 then 1 else normalized u j*wave j x) =
        spike 0 1 j + normalized u j*wave j x := by
      by_cases hj : j=0 <;> simp [hj,spike,normalized]
    simp_rw [h]
    have hsp : Summable (spike 0 (1:ℂ)) :=
      summable_of_ne_finset_zero (s:=({0}:Finset ℤ)) (fun i hi => if_neg (by simpa using hi))
    rw [Summable.tsum_add hsp hs,tsum_eq_single (f:=spike 0 (1:ℂ)) 0 (fun i hi => if_neg hi)]
    simp [eval,spike]
  unfold eval at ⊢
  rw [← e.tsum_eq (fun j => u j*wave j x)]
  calc
    _ = ∑' j, (u 1*wave 1 x)*(if j=0 then 1 else normalized u j*wave j x) := by
      apply tsum_congr
      intro j
      change u (j+1)*wave (j+1) x = _
      by_cases hj : j=0
      · simp [hj]
      · rw [if_neg hj,normalized,if_neg hj,wave_add]
        field_simp [hu']
    _ = _ := by rw [tsum_mul_left,h0]; rfl

end KAM.III.Profile
