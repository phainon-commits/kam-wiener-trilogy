import KAM.III.FlowEdge
import Mathlib.Analysis.Real.Pi.Bounds

/-! The absorption and analytic tail conditions hold from one fixed sparse pair onwards. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

open Filter

theorem p_top (h : SparsePairs hw) : Tendsto (fun i : ℕ => (h.P i:ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro i
  have hi : h.index i < h.P i := CF.den_gt hw _
  exact Nat.cast_le.mpr (by have := h.index_ge i; omega)

theorem next_top (h : SparsePairs hw) : Tendsto (fun i : ℕ => (h.P (i+1):ℝ)) atTop atTop :=
  (p_top h).comp (tendsto_add_atTop_nat 1)

theorem tail_guard {P : ℕ} (hp : 1 ≤ (P:ℝ)) (hL : 0 < L)
    (hM : (L:ℝ) ≤ High.M P) (ha : 40960 ≤ (P:ℝ)^(0.1:ℝ)) :
    Guard P (radius L) := by
  let p := (P:ℝ)
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have h₀ : Real.log p * (L:ℝ) * 4096 ≤ p := by
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp' (0.1:ℝ))
    rw [Real.log_rpow hp'] at hlog
    have h₁ : Real.log p ≤ 10*p^(0.1:ℝ) := by linarith
    have h₂ := mul_le_mul h₁ hM (Nat.cast_nonneg L) (by positivity)
    calc
      _ ≤ 10*p^(0.1:ℝ)*High.M p*4096 := mul_le_mul_of_nonneg_right h₂ (by norm_num)
      _ = 40960*(p^(0.1:ℝ)*p^(0.71:ℝ)) := by unfold High.M; ring
      _ ≤ p^(0.1:ℝ)*(p^(0.1:ℝ)*p^(0.71:ℝ)) :=
        mul_le_mul_of_nonneg_right ha (by positivity)
      _ ≤ p := by
        rw [← Real.rpow_add hp',← Real.rpow_add hp']
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp
          (by norm_num : (0.1:ℝ)+(0.1+0.71) ≤ 1)
  intro k hk
  have hk' : p ≤ |(k:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact Nat.cast_le.mpr hk
  rw [weight,← Real.log_le_iff_le_exp hp']
  have h₁ : Real.log p ≤ radius L * p := by
    unfold radius Slow.width
    field_simp
    linarith only [h₀]
  refine h₁.trans ?_
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left hk' (radius_pos hL).le)
    (le_mul_of_one_le_left (mul_nonneg (radius_pos hL).le (abs_nonneg _))
      (by linarith [Real.pi_gt_three]))

theorem stage_late (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) :
    ∀ᶠ j : ℕ in atTop, ∀ t : ℝ, 0 < t → 3*t ≤ Shell.small 2 C r → t ≤ 1 →
    2*High.costD 0*(8*t) ≤ 1/512 → ∀ K L : ℕ, K = ⌊High.H (h.P (j+1))⌋₊ →
    K ≤ L → (L:ℝ) ≤ High.M (h.P (j+1)) → Stage h C t j K L := by
  have ht := next_top h
  filter_upwards [ht.eventually (budget_late movement_pos.le drive_pos.le slowFactor_one),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.1)).comp ht).eventually (eventually_ge_atTop 40960)]
    with j hb h₁
  intro t ht hs ho hr K L hk hl hm
  have hp : 1 ≤ (h.P (j+1):ℝ) := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hK : 0 < K := hk.symm ▸ (High.natural_split hp).1
  exact ⟨reg,ht,hs,ho,hr,hk,hl,hm,tail_guard hp (hK.trans_le hl) hm h₁,hb t ht.le ho⟩

end KAM.III.Flow
