import KAM.Supplement.BandOff
import KAM.III.PairPrevious
import KAM.III.HighPrefix

/-! Three pointwise divisor estimates used by the two sparse derivative tests.
The older jumps are handled only through a coarse bound on the previous Q. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

structure SlopeWindow (ω : ℝ) (P Q N : ℕ) : Prop where
  large : 1 ≤ (P:ℝ)
  lower : (P:ℝ) ^ (1.72:ℝ) / 2 ≤ Q
  upper : (Q:ℝ) ≤ 2 * (P:ℝ) ^ (1.72:ℝ)
  universal : ∀ q : ℕ, 0 < q → q ≤ N → (chord ω q)⁻¹ ^ 2 ≤ (Q:ℝ)^2
  off : ∀ q : ℕ, q ≤ N → ¬ P ∣ q → (chord ω q)⁻¹ ≤ P
  older : ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (P:ℝ)^(0.495:ℝ) →
    (chord ω q)⁻¹ ≤ 2 * (P:ℝ)^(0.085:ℝ) * q

lemma slope_past_point {p q d : ℝ} (hp : 1 ≤ p) (hq : 0 ≤ q)
    (h₁ : d ≤ p^(0.001:ℝ) * q^2) (h₂ : d ≤ p^(0.168:ℝ) + q) :
    d ≤ 2 * p^(0.085:ℝ) * q := by
  have h0 := zero_lt_one.trans_le hp
  by_cases hl : q ≤ p^(0.084:ℝ)
  · calc
      _ ≤ p^(0.001:ℝ) * (p^(0.084:ℝ) * q) := h₁.trans (by rw [sq]; gcongr)
      _ = p^(0.085:ℝ) * q := by
        rw [← mul_assoc, ← Real.rpow_add h0]; norm_num
      _ ≤ _ := by linarith [mul_nonneg (Real.rpow_nonneg h0.le (0.085:ℝ)) hq]
  · have h : p^(0.168:ℝ) ≤ p^(0.085:ℝ) * q := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_of_not_ge hl)
        (show 0 ≤ p^(0.085:ℝ) by positivity))
      rw [← Real.rpow_add h0]
      exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
    have h' := le_mul_of_one_le_left hq (Real.one_le_rpow hp (by norm_num : (0:ℝ) ≤ 0.085))
    linarith

lemma slope_old_cut {p u : ℝ} (hp : 1 ≤ p) (hu : 0 ≤ u)
    (hgap : 2 < p^(0.01:ℝ)) (hpu : p ≤ 2 * u ^ 2) :
    p^(0.495:ℝ) < u := by
  have hp' := zero_lt_one.trans_le hp
  have he := mul_lt_mul_of_pos_right hgap (show 0 < (p^(0.495:ℝ)) ^ 2 by positivity)
  rw [← Real.rpow_mul_natCast hp'.le, ← Real.rpow_add hp',
    show (0.01:ℝ) + 0.495 * (↑(2:ℕ):ℝ) = 1 by norm_num, Real.rpow_one] at he
  rw [Real.rpow_mul_natCast hp'.le] at he
  exact lt_of_pow_lt_pow_left₀ 2 hu (by linarith)

theorem slope_window {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) :
    ∀ᶠ j in atTop, SlopeWindow ω (h.P j) (h.Q j) (cut (h.P j)) := by
  have hgap := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.01)).comp
    (Flow.p_top h)).eventually_gt_atTop 2
  filter_upwards [band_q_wide h, hgap, eventually_gt_atTop 0] with j hj hg hj0
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj0)
  simp only [Nat.succ_eq_add_one] at hj ⊢
  have hp : 1 ≤ (h.P (j+1):ℝ) := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  refine ⟨hp,(h.Q_bounds _).1,(h.Q_bounds _).2,?_,?_,?_⟩
  · intro q hq hn
    have hm := hj.2
    exact High.before_den hw (k := h.index (j+1)+2) hq
      (show q < h.Q (j+1) by omega)
  · intro q hn hoff
    have ho : ¬ ((h.P (j+1):ℤ) ∣ (q:ℤ)) := by exact_mod_cast hoff
    apply band_off_divisor h (j+1) hj.1 _ ho
    rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    have hm := hj.2
    exact_mod_cast (show 8*q ≤ h.Q (j+1) by omega)
  · intro q hq hl
    apply slope_past_point hp (Nat.cast_nonneg q)
    · have hd := Jump.dioph_of_successors hw (by norm_num : (0:ℝ) ≤ 2) h.successor_cap
      have hq0 : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
      have he := hd _ hq0
      rw [Int.cast_natCast, abs_of_nonneg (by positivity), Real.rpow_two] at he
      have hq' := chord_pos hw hq0
      have hd' : (chord ω q)⁻¹ ≤ (q:ℝ)^2 :=
        (inv_le_iff_one_le_mul₀ hq').mpr (by rw [mul_comm]; exact he)
      exact hd'.trans (le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow hp (by norm_num)))
    · have hU := slope_old_cut hp (Nat.cast_nonneg (h.U (j+1))) hg
        (by exact_mod_cast (h.P_bounds (j+1)).2)
      have hu : q < h.U (j+1) := by exact_mod_cast hl.trans_lt hU
      have hQQ := (h.previous_Q j).trans (Real.rpow_le_rpow_of_exponent_le hp
        (by norm_num : (101/602:ℝ) ≤ 0.168))
      exact (h.below_U j q hq hu).trans (add_le_add_left hQQ _)

end KAM.Supplement
