import KAM.II.CentralOthers

/-! A near-extremal column forces a near-unit central coefficient. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω τ γ r s U : ℝ} {N L a : ℕ} {w : Window ω N} {f : Strip.Seq}

theorem peak_inequality {p x : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    p+x*Real.sqrt (1-p^2) ≤ 1+x^2-(1-p)/2 := by
  have hh : 0 ≤ 1-p^2 := sub_nonneg.mpr (pow_le_one₀ hp hu)
  nlinarith only [Real.sq_sqrt hh,sq_nonneg (x-Real.sqrt (1-p^2)/2),sq_nonneg (1-p)]

theorem Anchor.mass (ha : Anchor ω r s N L a f) (hl : w.Far (r-s) L)
    (h : Assumptions ω τ γ r s) (hf : Localized L U f) (hU : 0 ≤ U) (pf : Phase f) :
    centralValue ω r s N L f ≤
      1+(neighborFactor r s)^2*(w.xi (r-s) L)^2+peakFactor r s*U-(1-‖f a‖)/2 := by
  have he := mul_le_mul_of_nonneg_right (ha.single hl h hf) (norm_nonneg _ : 0 ≤ ‖f a‖)
  rw [add_mul,one_mul] at he
  have hc := centralFactor_pos r s
  have hu := mul_le_of_le_one_right
    (by positivity : 0 ≤ 2^⌈r⌉₊*(centralFactor r s*U)) (pf.coeff a)
  have hp := peak_inequality (x := neighborFactor r s*w.xi (r-s) L) (norm_nonneg _) (pf.coeff a)
  rw [centralValue,← Finset.add_sum_erase _ _ ha.mem]
  apply (add_le_add he (ha.rest hl h hf hU pf)).trans
  unfold peakFactor
  linarith only [hp,hu]

theorem Window.Far.absolute (hl : w.Far (r-s) L) (h : Assumptions ω τ γ r s)
    (hf : Localized L U f) (hU : 0 ≤ U) (pf : Phase f) :
    centralValue ω r s N L f ≤
      1+(neighborFactor r s)^2*(w.xi (r-s) L)^2+peakFactor r s*U := by
  rcases le_or_gt (centralValue ω r s N L f) 1 with he|he
  · apply he.trans
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (le_add_of_nonneg_right (mul_nonneg (peakFactor_pos _ _).le hU))
  obtain ⟨a,ha⟩ := hl.anchor h pf he
  exact (ha.mass hl h hf hU pf).trans (sub_le_self _ (div_nonneg (sub_nonneg.mpr (pf.coeff a)) zero_le_two))

end KAM.II
