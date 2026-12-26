import KAM.III.SharpRange
import KAM.III.ProfileLinearUpper

/-! The aligned inverse square, with its exact leading coefficient. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem factor_sq {P Q R : ℝ} (hP₁ : 1 ≤ P) (hQ : 0 < Q) (hR : 0 ≤ R)
    (hRsmall : R ≤ 1/1024) (ha : P/Q ≤ 2*R) (he : R = P^(-0.01:ℝ)) :
    ((1+P/Q)/(1-3/P^2))^2 ≤ 1+21*R := by
  have hP₀ := zero_lt_one.trans_le hP₁
  have hSmall : 3/P^2 ≤ 3*R := by
    rw [he,← mul_one_div,one_div,← Real.rpow_two,← Real.rpow_neg hP₀.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hP₁ (by norm_num)) (by norm_num)
  have hb₀ : 0 < 1-3/P^2 := by
    have hs : R ≤ 1/1024 := hRsmall
    linarith only [hSmall,hs]
  have hfrac : (1+P/Q)/(1-3/P^2) ≤ 1+10*R := by
    apply (div_le_iff₀ hb₀).2
    have hB1 : 1+10*R ≤ 2 := by linarith [hRsmall]
    have H := mul_le_mul hB1 hSmall (show 0 ≤ 3/P^2 by positivity)
      (by norm_num : 0 ≤ (2:ℝ))
    nlinarith only [ha,H,hR]
  have hs : R ≤ 1/1024 := hRsmall
  have Hsq : ((1+P/Q)/(1-3/P^2))^2 ≤ 1+21*R :=
    (pow_le_pow_left₀ (by positivity) hfrac 2).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hs hR,hR])
  exact Hsq

theorem aligned_inverse (h : SparsePairs hw) (j : ℕ)
    (hP : 2 ≤ (h.P j:ℝ)) (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    {i : ℤ} (hi : 0 < i) (hd : (h.P j:ℤ) ∣ i)
    (hiQ : (i:ℝ) ≤ (h.Q j:ℝ)/2) :
    4*Real.pi^2*((chord ω i)⁻¹)^2 ≤
      ((h.P j:ℝ)*h.Q j/(i:ℝ))^2*(1+21*(h.P j:ℝ)^(-0.01:ℝ)) := by
  lift i to ℕ using hi.le
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
  obtain ⟨n,hn⟩ := Int.natCast_dvd_natCast.mp hd
  have hn' : 0 < n := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hn
    omega
  rw [Int.cast_natCast] at hiQ ⊢
  have hq : 0 < (h.Q j:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hv := factor_sq (by linarith : 1 ≤ (h.P j:ℝ)) hq (by positivity) hs
    (Profile.sparse_cluster_small_errors h j).1 rfl
  have ha := Profile.low_aligned_row hw (CF.pair hw (h.index j+1)) hP
    (hn.trans (Nat.mul_comm _ _)) hn' hiQ
  have hg := ha.trans (mul_le_mul_of_nonneg_left hv (by unfold gain; positivity))
  change 4*Real.pi^2*Strip.K ω r i ≤ gain r (h.P j) (h.Q j) i * _ at hg
  rw [Strip.K,gain,div_eq_mul_inv,← inv_pow,Real.rpow_sub hi' (-r) 2,Real.rpow_two] at hg
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hi' (-r))
  rw [div_pow]
  refine le_trans ?_ (hg.trans ?_) <;> apply le_of_eq <;> ring

end KAM.III.Sharp
