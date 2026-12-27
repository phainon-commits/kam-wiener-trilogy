import KAM.Supplement.WideReady
import KAM.II.FixedStar

/-! Large previous denominators and the divisor bound up to the next jump. -/
noncomputable section
namespace KAM.III.ReadyPairs

open KAM.I KAM.I.Strip
variable {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)

theorem previous_Q (j : ℕ) : (h.Q j:ℝ) ≤ (h.P (j+1):ℝ)^(0.167775:ℝ) := by
  let u : ℝ := h.U (j+1)
  let q : ℝ := h.Q j
  let p : ℝ := h.P (j+1)
  have hu : 0 < u := Nat.cast_pos.mpr (den_pos hw _)
  have hq : 0 < q := Nat.cast_pos.mpr (den_pos hw _)
  have hp : u^2 ≤ p := by dsimp [u,p]; exact_mod_cast (h.P_bounds (j+1)).1
  have hp₁ : 1 ≤ p := Nat.one_le_cast.mpr (den_pos hw _)
  have hp₀ := zero_lt_one.trans_le hp₁
  have he : u^(-(1.01:ℝ)) ≤ h.H*q^(-(3.01:ℝ)) := by
    simpa only [show 4-r= -(1.01:ℝ) by norm_num [r],show 2-r= -(3.01:ℝ) by norm_num [r]]
      using h.delay_eq j
  rw [Real.rpow_neg hu.le,Real.rpow_neg hq.le,inv_eq_one_div,← div_eq_mul_inv,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos hq _),one_mul] at he
  have hu' : u^(1.01:ℝ) ≤ p^(0.505:ℝ) := by
    rw [show (1.01:ℝ)=2*0.505 by norm_num,Real.rpow_mul hu.le,Real.rpow_two]
    exact Real.rpow_le_rpow (sq_nonneg _) hp (by norm_num)
  apply (Real.rpow_le_rpow_iff hq.le (Real.rpow_nonneg hp₀.le _) (by norm_num : (0:ℝ)<3.01)).mp
  calc
    _ ≤ h.H*u^(1.01:ℝ) := he
    _ ≤ p^(0.0000001:ℝ)*p^(0.505:ℝ) :=
      mul_le_mul (h.H_small (j+1)) hu' (by positivity) (by positivity)
    _ ≤ (p^(0.167775:ℝ))^(3.01:ℝ) := by
      rw [← Real.rpow_add hp₀,← Real.rpow_mul hp₀.le]
      exact Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num)

theorem below_U (j k : ℕ) (hk : 1 ≤ k) (hu : k < h.U (j+1)) :
    (chord ω k)⁻¹ ≤ (h.Q j:ℝ)+(k:ℝ) := by
  have hc := chord_pos hw (by exact_mod_cast (Nat.ne_of_gt hk) : (k:ℤ) ≠ 0)
  apply (inv_le_iff_one_le_mul₀ hc).2
  by_cases he : k < h.Q j
  · let u := CF.pair hw (h.index j+1)
    have hl : u.q < u.Q := KAM.II.Fixed.strict hw (by omega)
    have hh := (u.chord_pair hl).1.trans
      (mul_le_mul_of_nonneg_left (u.chord_best hl hk he) u.Qpos.le)
    change 2 ≤ (h.Q j:ℝ)*chord ω k at hh
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc.le]
  · obtain ⟨i,hi,hi'⟩ := CF.bracket hw hk
    have hleft : h.index j+2 ≤ i := by
      by_contra! hh
      have hle := KAM.II.den_mono hw (show i+1 ≤ h.index j+2 by omega)
      have he' : h.Q j ≤ k := le_of_not_gt he
      change CF.den hw (i+1) ≤ h.Q j at hle
      omega
    have hright : i < h.index (j+1) := by
      by_contra! hh
      have hle := KAM.II.den_mono hw hh
      exact (not_le_of_gt hu) (hle.trans hi)
    have hMono : Monotone h.index := monotone_nat_of_le_succ fun j =>
      (Nat.le_add_right _ 2).trans (h.separated j)
    have hOrd : ∀ a, i ≠ h.index a ∧ i ≠ h.index a+1 := by
      intro a
      by_cases ha : a ≤ j
      · have := hMono ha
        omega
      · have := hMono (show j+1 ≤ a by omega)
        omega
    have hstart := h.index_mono (show 0 ≤ j by omega)
    have hs := h.ordinary i (by omega) hOrd
    have hQ : (CF.den hw (i+1):ℝ) ≤ 2*k := by
      have hm := KAM.II.den_mono hw (Nat.sub_le i 1)
      rw [hs,Nat.cast_add,two_mul]
      exact add_le_add (Nat.cast_le.mpr hi) (Nat.cast_le.mpr (hm.trans hi))
    let u := CF.pair hw i
    have hlu : u.q < u.Q := hi.trans_lt hi'
    have hh := (u.chord_pair hlu).1.trans
      (mul_le_mul_of_nonneg_left (u.chord_best hlu hk hi') u.Qpos.le)
    change 2 ≤ (CF.den hw (i+1):ℝ)*chord ω k at hh
    have hm := mul_le_mul_of_nonneg_right hQ hc.le
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (h.Q j)) hc.le]

end KAM.III.ReadyPairs
