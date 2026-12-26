import KAM.III.HighBand
import KAM.III.PairTail

/-! One record estimate for the force tail, curvature and its derivative.
The maximum in the denominator includes the current scale. -/
noncomputable section
namespace KAM.III.Bands
open KAM.I KAM.I.Strip KAM.II

structure Budget (p S d δ : ℝ) : Prop where
  lo : 0 ≤ d
  hi : d ≤ 3
  first : (High.M p ≤ S ∧ 2+0.71*(d-r) ≤ δ) ∨ (0 ≤ 4+d-r ∧ (4+d-r)/2 ≤ δ)
  second : 3.44+d-r ≤ δ
  late : 2+d-r ≤ δ

theorem tail_budget {p S : ℝ} (h : High.M p ≤ S) : Budget p S 0 (-1.5571) :=
  ⟨le_rfl,by norm_num,.inl ⟨h,by norm_num [r]⟩,by norm_num [r],by norm_num [r]⟩

theorem curvature_budget {p S : ℝ} : Budget p S 2 0.495 :=
  ⟨by norm_num,by norm_num,.inr ⟨by norm_num [r],by norm_num [r]⟩,
    by norm_num [r],by norm_num [r]⟩

theorem third_budget {p S : ℝ} : Budget p S 3 1.43 :=
  ⟨by norm_num,le_rfl,.inr ⟨by norm_num [r],by norm_num [r]⟩,
    by norm_num [r],by norm_num [r]⟩

variable {p S d δ q Q : ℝ}

theorem ratio_left (hs : 0 < S) (hq : 0 < q) (hd : 0 ≤ d) (hr : d ≤ r) :
    S^d * (max S q)^(-r) ≤ q^(d-r) := by
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs.le (le_max_left S q) hd)
    (by positivity : 0 ≤ (max S q)^(-r))).trans ?_
  rw [← Real.rpow_add (lt_max_of_lt_left hs),← sub_eq_add_neg]
  exact Real.rpow_le_rpow_of_nonpos hq (le_max_right _ _) (sub_nonpos.mpr hr)

theorem ratio_right (hs : 0 < S) (hr : 0 ≤ r) (q d : ℝ) :
    S^d * (max S q)^(-r) ≤ S^(d-r) := by
  rw [sub_eq_add_neg,Real.rpow_add hs]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs
    (le_max_left S q) (neg_nonpos.mpr hr)) (by positivity)

theorem first_record (hp : 1 ≤ p) (hs : 0 < S) (hq : 0 < q)
    (hb : Budget p S d δ) (hqp : q ≤ p^(1/2:ℝ))
    (hQ : 0 ≤ Q) (hQp : Q ≤ p) (hQ' : Q ≤ 2*q^(2:ℝ)) :
    Q^2 * (S^d * (max S q)^(-r)) ≤ 4*p^δ := by
  have hp' := zero_lt_one.trans_le hp
  rcases hb.first with ⟨hm,he⟩ | ⟨hn,he⟩
  · have hM : 0 < High.M p := Real.rpow_pos_of_pos hp' _
    calc
      _ ≤ p^2 * S^(d-r) := mul_le_mul (pow_le_pow_left₀ hQ hQp _)
        (ratio_right hs (by norm_num [r]) _ _) (by positivity) (by positivity)
      _ ≤ p^2 * (High.M p)^(d-r) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hM hm (by unfold r; linarith [hb.hi])) (by positivity)
      _ ≤ _ := by
        unfold High.M
        rw [← Real.rpow_two,← Real.rpow_mul hp'.le,← Real.rpow_add hp']
        exact (Real.rpow_le_rpow_of_exponent_le hp he).trans
          (le_mul_of_one_le_left (by positivity) (by norm_num))
  · have he' : (4+d-r)/2 = 1/2*(4+d-r) := by ring
    rw [he'] at he
    calc
      _ ≤ (2*q^(2:ℝ))^2 * q^(d-r) := mul_le_mul (pow_le_pow_left₀ hQ hQ' _)
        (ratio_left hs hq hb.lo (by unfold r; linarith [hb.hi])) (by positivity) (by positivity)
      _ = 4*q^(4+d-r) := by
        rw [mul_pow,← Real.rpow_two (q^(2:ℝ)),← Real.rpow_mul hq.le,
          mul_assoc,← Real.rpow_add hq,show (2:ℝ)*2+(d-r)=4+d-r by ring]
        norm_num
      _ ≤ 4*(p^(1/2:ℝ))^(4+d-r) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq.le hqp hn) (by norm_num)
      _ ≤ _ := by
        rw [← Real.rpow_mul hp'.le]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp he) (by norm_num)

theorem second_record (hp : 1 ≤ p) (hs : 0 < S) (hb : Budget p S d δ)
    (hQ : 0 ≤ Q) (hQp : Q ≤ 2*p^(1.72:ℝ)) :
    Q^2 * (S^d * (max S p)^(-r)) ≤ 4*p^δ := by
  have hp' := zero_lt_one.trans_le hp
  calc
    _ ≤ (2*p^(1.72:ℝ))^2 * p^(d-r) := mul_le_mul (pow_le_pow_left₀ hQ hQp _)
      (ratio_left hs hp' hb.lo (by unfold r; linarith [hb.hi])) (by positivity) (by positivity)
    _ = 4*p^(3.44+d-r) := by
      rw [mul_pow,← Real.rpow_two (p^(1.72:ℝ)),← Real.rpow_mul hp'.le,
        mul_assoc,← Real.rpow_add hp',show (1.72:ℝ)*2+(d-r)=3.44+d-r by ring]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp hb.second) (by norm_num)

end KAM.III.Bands
