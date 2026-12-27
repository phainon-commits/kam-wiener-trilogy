import KAM.Supplement.WidePrevious

/-! Future weighted divisor rows with the bounded delay factor retained. -/
noncomputable section
namespace KAM.III.ReadyPairs

open KAM.I KAM.I.Strip
variable {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)

private theorem denW_of_successor {i : ℕ} {c e : ℝ} (_hc : 0 ≤ c)
    (hs : (CF.den hw (i+1):ℝ) ≤ c*(CF.den hw i:ℝ)^e) :
    (CF.pair hw i).W r ≤ c^2*(CF.den hw i:ℝ)^(2*e-r) := by
  let q : ℝ := CF.den hw i
  have hq : 0 < q := Nat.cast_pos.mpr (den_pos hw _)
  change q^(-r)*(CF.den hw (i+1):ℝ)^2 ≤ c^2*q^(2*e-r)
  calc
    _ ≤ q^(-r)*(c*q^e)^2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) (by positivity)
    _ = _ := by
      rw [mul_pow,← Real.rpow_two (q^e),← Real.rpow_mul hq.le,mul_comm e 2,
        mul_left_comm,← Real.rpow_add hq]
      congr 2
      ring

theorem denW_sharp {i : ℕ} (hi : h.index 0 ≤ i) :
    (CF.pair hw i).W r ≤ 4*(CF.den hw i:ℝ)^(4-r) := by
  simpa only [show (2:ℝ)^2=4 by norm_num,show (2:ℝ)*2=4 by norm_num] using
    denW_of_successor (by norm_num : (0:ℝ) ≤ 2) (h.successor_sharp i hi)

theorem denW_global (i : ℕ) :
    (CF.pair hw i).W r ≤ 4*h.H^2*(CF.den hw i:ℝ)^(4-r) := by
  have he := denW_of_successor (show 0 ≤ 2*h.H from mul_nonneg (by norm_num) (zero_le_one.trans h.H_ge)) (h.successor_cap i)
  rw [mul_pow,show (2:ℝ)^2=4 by norm_num,show (2:ℝ)*2=4 by norm_num] at he
  exact he

theorem ordinary_successor (i : ℕ) (hi : h.index 0 ≤ i)
    (ho : ∀ j, i ≠ h.index j ∧ i ≠ h.index j+1) :
    (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ) := by
  rw [h.ordinary i hi ho,Nat.cast_add,two_mul]
  exact add_le_add le_rfl (Nat.cast_le.mpr (KAM.II.den_mono hw (Nat.sub_le i 1)))

theorem denW_ordinary (i : ℕ) (hi : h.index 0 ≤ i)
    (ho : ∀ j, i ≠ h.index j ∧ i ≠ h.index j+1) :
    (CF.pair hw i).W r ≤ 4*(CF.den hw i:ℝ)^(2-r) := by
  have he : (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ)^(1:ℝ) := by
    simpa only [Real.rpow_one] using h.ordinary_successor i hi ho
  simpa only [show (2:ℝ)^2=4 by norm_num,mul_one] using
    denW_of_successor (by norm_num : (0:ℝ) ≤ 2) he

theorem tail_after_Q (j i : ℕ) (hi : h.index j+2 ≤ i) :
    (CF.pair hw i).W r ≤ 4*h.H*(h.Q j:ℝ)^(2-r) := by
  have hstart := h.index_mono (show 0 ≤ j by omega)
  have hstart' : h.index 0 ≤ i := by omega
  by_cases he : ∃ a, i=h.index a ∨ i=h.index a+1
  · obtain ⟨a,ha⟩ := he
    have hja : j+1 ≤ a := by
      by_contra! ht
      have hm := h.index_mono (show a ≤ j by omega)
      omega
    have hm : (h.U (j+1):ℝ) ≤ CF.den hw i := by
      refine Nat.cast_le.mpr (KAM.II.den_mono hw ?_)
      have hh := h.index_mono hja
      omega
    have hp : (0:ℝ) < h.U (j+1) := Nat.cast_pos.mpr (den_pos hw _)
    rw [mul_assoc]
    refine (h.denW_sharp hstart').trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (Real.rpow_le_rpow_of_nonpos hp hm (by norm_num [r])).trans (h.delay_eq j)
  · refine (h.denW_ordinary i hstart'
      (fun a => ⟨fun hh => he ⟨a,Or.inl hh⟩,fun hh => he ⟨a,Or.inr hh⟩⟩)).trans ?_
    have hr := Real.rpow_le_rpow_of_nonpos
      (Nat.cast_pos.mpr (den_pos hw (h.index j+2))) (Nat.cast_le.mpr (KAM.II.den_mono hw hi))
      (by norm_num [r] : 2-r ≤ 0)
    exact mul_le_mul (by linarith only [h.H_ge]) hr (by positivity)
      (mul_nonneg (by norm_num) (zero_le_one.trans h.H_ge))

end KAM.III.ReadyPairs
