import KAM.III.ProfileTransitionConvolution
import KAM.III.ProfileTransitionTransfer

/-! The Fourier error left by restricting the resonant profile. -/
noncomputable section
namespace KAM.III.Profile

theorem progression_convolution_tail (p : Phase) (f : ℝ → ℂ)
    (hf : Continuous f) (hmag : ∀ x, ‖f x‖ ≤ 1) (P Q l : ℤ) {H : ℕ} (hH : 0 < H) :
    ‖unitCoeff (fun x => phaseExp p ((P:ℝ)*x)*f x) (Q+l*P) -
      ∑ n ∈ Finset.Icc (-(H:ℤ)) H,
        unitCoeff (phaseExp p) n * unitCoeff f (Q+(l-n)*P)‖ ≤
      2*(p.cost^2+p.cost)/H := by
  let I := Finset.Icc (-(H:ℤ)) (H:ℤ)
  let g := fun n : ℤ => unitCoeff (phaseExp p) n
  let A := fun n : ℤ => g n * unitCoeff f (Q+(l-n)*P)
  let B := fun n : ℤ => if n ∈ I then A n else 0
  let E := fun n : ℤ => if H < n.natAbs then A n else 0
  let R := fun n : ℤ => if H < n.natAbs then ‖g n‖ else 0
  have hI (n : ℤ) : n ∈ I ↔ n.natAbs ≤ H := by
    unfold I
    rw [Finset.mem_Icc]
    omega
  have hs := (phaseExp_fourier_mem p).abs_summable le_rfl
  change Summable (fun n : ℤ => ‖g n‖) at hs
  have hA (n : ℤ) : ‖A n‖ ≤ ‖g n‖ := by
    dsimp only [A]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (coeff_bound hmag _) (norm_nonneg _)).trans_eq (mul_one _)
  have hRs : Summable R := hs.of_nonneg_of_le
    (fun n => by unfold R; split_ifs <;> positivity)
    (fun n => by
      unfold R
      split_ifs
      · exact le_rfl
      · exact norm_nonneg _)
  have hEn (n : ℤ) : ‖E n‖ ≤ R n := by
    unfold E R
    split_ifs
    · exact hA n
    · rw [norm_zero]
  have hEs := hRs.of_nonneg_of_le (fun n => norm_nonneg (E n)) hEn
  have hBs : Summable B := summable_of_ne_finset_zero (s:=I) fun n hn => if_neg hn
  have hsum (n : ℤ) : A n = B n+E n := by
    unfold B E
    by_cases hn : H < n.natAbs
    · rw [if_neg (fun hi => (not_le.mpr hn) ((hI n).mp hi)),if_pos hn,zero_add]
    · rw [if_pos ((hI n).mpr (le_of_not_gt hn)),if_neg hn,add_zero]
  have hc := profile_progression_convolution p f hf hmag P (Q+l*P)
  simp_rw [show ∀ n : ℤ, Q+l*P-n*P = Q+(l-n)*P by intro n; ring] at hc
  change unitCoeff (fun x => phaseExp p ((P:ℝ)*x)*f x) (Q+l*P) = ∑' n, A n at hc
  change ‖unitCoeff _ _ - ∑ n ∈ I, A n‖ ≤ _
  rw [hc,tsum_congr hsum,hBs.tsum_add hEs.of_norm]
  have hfin : (∑' n, B n) = ∑ n ∈ I, A n := by
    rw [tsum_eq_sum (s:=I) (fun n hn => if_neg hn)]
    exact Finset.sum_congr rfl fun n hn => if_pos hn
  rw [hfin,add_sub_cancel_left]
  have htail := quadratic_fourier_tail (fun n => ‖g n‖) (fun n => norm_nonneg (g n))
    (add_nonneg (sq_nonneg _) p.cost_nonneg)
    (fun n hn => phase_exp_fourier_quadratic p hn) hH
  exact ((norm_tsum_le_tsum_norm hEs).trans (hEs.tsum_le_tsum hEn hRs)).trans htail

theorem transition_profile_convolution (p : Phase) (f : ℝ → ℂ)
    (hf : Continuous f) (hmag : ∀ x, ‖f x‖ ≤ 1) (P Q : ℤ) {H : ℕ} (hH : 0 < H)
    {T x ε δ : ℝ} (hT : 0 < T) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (he : 0 ≤ ε) (hδ : 0 ≤ δ) (hp : 2*Real.pi*p.cost/T ≤ (1+ε)*x)
    (ha : ∑ j ∈ Finset.Icc (-(2*(H:ℤ))) (2*(H:ℤ)),
      ‖unitCoeff f (Q+j*P)‖ ≤ 1+δ) :
    (1-x)*(∑ l ∈ Finset.Icc (-(H:ℤ)) H, w l *
      ‖unitCoeff (fun y => phaseExp p ((P:ℝ)*y)*f y) (Q+l*P)‖) ≤
      C T+(δ+ε+δ*ε)*mass+mass*(2*(p.cost^2+p.cost)/H) := by
  let I := Finset.Icc (-(H:ℤ)) (H:ℤ)
  let V := Finset.Icc (-(2*(H:ℤ))) (2*(H:ℤ))
  let a := fun j : ℤ => unitCoeff f (Q+j*P)
  let F := fun l : ℤ => unitCoeff (fun y => phaseExp p ((P:ℝ)*y)*f y) (Q+l*P)
  let E := 2*(p.cost^2+p.cost)/H
  refine transition_transfer p a F I I V (fun l hl n hn => ?_) hT hx hx' he hδ hp ha ?_
  · simp only [I,V,Finset.mem_Icc] at hl hn ⊢
    omega
  · have hrow (l : ℤ) : ‖F l-(∑ n ∈ I, unitCoeff (phaseExp p) n*a (l-n))‖ ≤ E :=
      progression_convolution_tail p f hf hmag P Q l hH
    calc
      _ ≤ ∑ l ∈ I, w l*E := Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (hrow l) (weight_nonneg l)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        have hmass : ∑ l ∈ I, w l ≤ mass :=
          weight_summable.sum_le_tsum I fun l _ => weight_nonneg l
        have hE : 0 ≤ E := by
          dsimp only [E]
          exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) p.cost_nonneg))
            (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right hmass hE

end KAM.III.Profile
