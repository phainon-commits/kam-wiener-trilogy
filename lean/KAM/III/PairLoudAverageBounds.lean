import KAM.III.PairLoudCommonStationary
import KAM.III.PairLoudCellAverage
import KAM.III.PositiveTransition

noncomputable section
namespace KAM.III.History.LoudPhase
open Finset Set Filter MeasureTheory KAM.II.Packet Loud

theorem mask_norm (x : ℝ) : ‖mask x‖ ≤ 2 :=
  (norm_sub_le _ _).trans_eq (by rw [waveR_norm,norm_one]; norm_num)

theorem mask_lipschitz (x y : ℝ) : ‖mask x-mask y‖ ≤ unitSlope*|x-y| := by
  rw [show mask x-mask y=waveR y-waveR x by unfold mask; ring,abs_sub_comm]
  exact Positive.waveR_lipschitz x y

theorem mask_factor_perturbation (e a b t v w : ℝ) :
    ‖waveR e*(mask a-waveR t*mask b)-mask v*mask w‖ ≤
      unitSlope*(4*|e|+|a-v|+|b-v|+2*|t-w|) := by
  let J := mask a-waveR t*mask b
  have hJ : ‖J‖ ≤ 4 := by
    unfold J
    apply (norm_sub_le ..).trans
    rw [norm_mul,waveR_norm,one_mul]
    linarith only [mask_norm a,mask_norm b]
  have h₁ : ‖(waveR e-1)*J‖ ≤ 4*unitSlope*|e| := by
    have H := Positive.waveR_lipschitz 0 e
    have h0 : waveR 0=1 := by
      rw [show waveR 0=1-mask 0 by unfold mask; ring,mask_zero,sub_zero]
    rw [h0,sub_zero] at H
    rw [norm_mul]
    exact (mul_le_mul H hJ (norm_nonneg _) (by positivity [Positive.unitSlope_one])).trans_eq (by ring)
  have h₂ : ‖waveR t*(mask v-mask b)‖ ≤ unitSlope*|b-v| := by
    rw [norm_mul,waveR_norm,one_mul,abs_sub_comm]
    exact mask_lipschitz _ _
  have h₃ : ‖(waveR w-waveR t)*mask v‖ ≤ 2*unitSlope*|t-w| := by
    rw [norm_mul]
    exact (mul_le_mul (Positive.waveR_lipschitz t w) (mask_norm v) (norm_nonneg _)
      (by positivity [Positive.unitSlope_one])).trans_eq (by rw [abs_sub_comm]; ring)
  have he : waveR e*J-mask v*mask w =
      (waveR e-1)*J+(mask a-mask v)+waveR t*(mask v-mask b)+(waveR w-waveR t)*mask v := by
    unfold J
    conv_lhs => unfold mask
    conv_rhs => unfold mask
    ring
  change ‖waveR e*J- _‖ ≤ _
  rw [he]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add h₁ (mask_lipschitz a v))) h₂)) h₃) |>.trans_eq ?_
  ring

def averagedCell {U : ℕ} (C : ℕ → ℝ → ℂ) (x : ℝ) : ℂ :=
  (U:ℝ)⁻¹ • ∑ n ∈ range U, C n x

theorem averaged_budget {U : ℕ} (hU : 0 < U) {C : ℕ → ℝ → ℂ} {M : ℝ}
    (hC : ∀ n < U, IteratedBudget 2 M (C n)) : IteratedBudget 2 M (averagedCell (U:=U) C) := by
  have H (S : Finset ℕ) (hs : S ⊆ range U) :
      IteratedBudget 2 ((S.card:ℝ)*M) (fun x => ∑ n ∈ S, C n x) := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa using (IteratedBudget.const (E:=ℝ) 2 (0:ℂ))
    | insert n S hn ih =>
      have hn' := mem_range.mp (hs (mem_insert_self n S))
      have hS : S ⊆ range U := (Finset.subset_insert n S).trans hs
      have H := (hC n hn').add (ih hS)
      change IteratedBudget 2 _ (fun x => ∑ n ∈ insert n S, C n x)
      rw [card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one, add_comm (S.card:ℝ) 1, one_add_mul]
      simp only [sum_insert hn]
      exact H
  have H' := (H (range U) Finset.Subset.rfl).const_smul ((U:ℝ)⁻¹)
  have hp : 0 < (U:ℝ) := Nat.cast_pos.mpr hU
  have hB : |(U:ℝ)⁻¹| * ((#(range U):ℝ)*M)=M := by
    rw [abs_of_pos (inv_pos.mpr hp),card_range,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
  change IteratedBudget 2 M (fun x => (U:ℝ)⁻¹ • ∑ n ∈ range U, C n x)
  simpa only [Real.norm_eq_abs,hB] using H'

theorem averaged_lower {U : ℕ} (hU : 0 < U) {C : ℕ → ℝ → ℂ} {x δ ε : ℝ}
    (hδ : δ ∈ Icc (0:ℝ) (1/40)) (S : Finset ℕ) (hS : S ⊆ range U)
    (hCard : (U:ℝ)/8000 ≤ (S.card:ℝ)) (v w : ℕ → ℝ)
    (hv : ∀ n < U, v n ∈ Icc (0:ℝ) δ) (hw : ∀ n < U, w n ∈ Icc (0:ℝ) δ)
    (hSat : ∀ n ∈ S, v n=δ ∧ w n=δ)
    (hErr : ∀ n < U, ‖C n x-mask (v n)*mask (w n)‖ ≤ ε) :
    2*Real.sin (Real.pi*δ)^2/8000-ε ≤ ‖averagedCell (U:=U) C x‖ := by
  let F := ∑ n ∈ range U, mask (v n)*mask (w n)
  let G := ∑ n ∈ range U, C n x
  have hp : 0 < (U:ℝ) := Nat.cast_pos.mpr hU
  have hF : (U:ℝ)/8000*(2*Real.sin (Real.pi*δ)^2) ≤ ‖F‖ :=
    (mul_le_mul_of_nonneg_right hCard (by positivity)).trans
      (many_masks (range U) S hS hδ v w (fun n hn => hv n (mem_range.mp hn))
        (fun n hn => hw n (mem_range.mp hn)) hSat)
  have hG : ‖G-F‖ ≤ (U:ℝ)*ε := by
    unfold F G
    rw [← sum_sub_distrib]
    exact (norm_sum_le ..).trans ((sum_le_sum fun n hn => hErr n (mem_range.mp hn)).trans_eq
      (by simp [nsmul_eq_mul]))
  have hNorm := norm_sub_le G (G-F)
  rw [show G-(G-F)=F by ring] at hNorm
  simp only [averagedCell,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  change _ ≤ (U:ℝ)⁻¹*‖G‖
  rw [← div_eq_inv_mul,le_div_iff₀ hp]
  linarith only [hF,hG,hNorm,show (2*Real.sin (Real.pi*δ)^2/8000-ε)*(U:ℝ)=
    (U:ℝ)/8000*(2*Real.sin (Real.pi*δ)^2)-(U:ℝ)*ε by ring]

end KAM.III.History.LoudPhase
