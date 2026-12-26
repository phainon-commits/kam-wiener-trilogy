import KAM.III.ProfileTransition

/-! Budget for the unique near-resonant lattice row and all other rows. -/
noncomputable section
namespace KAM.III.Profile

theorem resonant_unique {P J δ : ℝ} (hP : 0 < P) (hsep : 2*δ* |J| < P)
    {n k : ℤ} (h1 : |(n:ℝ)*P-J| ≤ δ* |J|) (h2 : |(k:ℝ)*P-J| ≤ δ* |J|) :
    n = k := by
  by_contra hnk
  have hp := abs_pos.mpr (sub_ne_zero.mpr hnk)
  have hnk' : 1 ≤ |(n-k:ℤ)| := by omega
  have hdist : P ≤ |((n-k:ℤ):ℝ)| *P := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ |((n-k:ℤ):ℝ)| by exact_mod_cast hnk') hP.le
  rw [← abs_of_pos hP,← abs_mul,Int.cast_sub,sub_mul,abs_of_pos hP] at hdist
  have hf := abs_sub ((n:ℝ)*P-J) ((k:ℝ)*P-J)
  have he : (n:ℝ)*P-J-((k:ℝ)*P-J) = (n:ℝ)*P-(k:ℝ)*P := by ring
  rw [he] at hf
  linarith

theorem resonant_sum (S : Finset ℤ) (a : ℤ → ℂ)
    {P J δ F R : ℝ} (hP : 0 < P) (hJ : J ≠ 0) (hδ : 0 < δ)
    (hsep : 2*δ* |J| < P) (hF : 0 ≤ F) (hR : 0 ≤ R)
    (hunit : ∀ n ∈ S, ‖a n‖ ≤ 1)
    (hderiv : ∀ n ∈ S, |(n:ℝ)*P-J| *‖a n‖ ≤ |J| *F)
    (hweight : ∀ n ∈ S, (|(n:ℝ)*P|/|J|)^r ≤ R) :
    (∑ n ∈ S, (|(n:ℝ)*P|/|J|)^r * ‖a n‖) ≤
      (1+δ)^r+(S.card:ℝ)*R*F/δ := by
  let t : ℤ → ℝ := fun n => (|(n:ℝ)*P|/|J|)^r * ‖a n‖
  let near := fun n : ℤ => |(n:ℝ)*P-J| ≤ δ* |J|
  let A := S.filter near
  have hcard : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro n hn k hk
    exact resonant_unique hP hsep (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hk).2
  have hr : 0 ≤ r := by norm_num [r]
  have hJ' := abs_pos.mpr hJ
  have hu (n) (hn : n ∈ A) : t n ≤ (1+δ)^r := by
    obtain ⟨hn,hh⟩ := Finset.mem_filter.mp hn
    change |(n:ℝ)*P-J| ≤ δ* |J| at hh
    have hsub := abs_add_le ((n:ℝ)*P-J) J
    rw [sub_add_cancel] at hsub
    have hq : |(n:ℝ)*P|/|J| ≤ 1+δ := by
      apply (div_le_iff₀ hJ').2
      linarith
    exact (mul_le_mul (Real.rpow_le_rpow (by positivity) hq hr)
      (hunit n hn) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hv (n) (hn : n ∈ S.filter (fun n => ¬near n)) : t n ≤ R*F/δ := by
    obtain ⟨hn,hh⟩ := Finset.mem_filter.mp hn
    change ¬ |(n:ℝ)*P-J| ≤ δ* |J| at hh
    have hd := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hh)) (norm_nonneg (a n))
    have hd' := hd.trans (hderiv n hn)
    have hcancel : δ*‖a n‖ ≤ F := (mul_le_mul_iff_right₀ hJ').mp
      (show |J| *(δ*‖a n‖) ≤ |J| *F by
        rw [show |J| *(δ*‖a n‖) = (δ* |J|)*‖a n‖ by ring]
        exact hd')
    have hdiv : ‖a n‖ ≤ F/δ := (le_div_iff₀ hδ).2 (by simpa [mul_comm] using hcancel)
    exact (mul_le_mul (hweight n hn) hdiv (norm_nonneg _) hR).trans_eq (by ring)
  have hsumA : (∑ n ∈ A, t n) ≤ (1+δ)^r := by
    refine (Finset.sum_le_sum hu).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    simpa using mul_le_mul_of_nonneg_right (show (A.card:ℝ) ≤ 1 by exact_mod_cast hcard)
      (show 0 ≤ (1+δ)^r by positivity)
  have hsumB : (∑ n ∈ S.filter (fun n => ¬near n), t n) ≤ (S.card:ℝ)*R*F/δ := by
    refine (Finset.sum_le_sum hv).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    have hc : ((S.filter (fun n => ¬near n)).card:ℝ) ≤ S.card := by
      exact_mod_cast Finset.card_filter_le S (fun n => ¬near n)
    calc
      _ ≤ (S.card:ℝ)*(R*F/δ) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  change (∑ n ∈ S, t n) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S near t]
  exact add_le_add hsumA hsumB

end KAM.III.Profile




