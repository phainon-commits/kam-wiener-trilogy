import KAM.III.SharpNormal
import KAM.III.SharpCoverage

/-! Retaining the observation fraction before optimizing the focused score. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

def Adjusted (P Q : ℕ) (F : Strip.Seq) (t m U : ℝ) :=
  ∀ s : Finset ℤ, (1-m/t)*(∑ k ∈ s, w k*‖F ((Q:ℤ)+k*(P:ℤ))‖) ≤
    Profile.C (clusterBudget P Q t)+U*error P

def penaltyBudget (P Q : ℕ) (t m U : ℝ) :=
  (Profile.C (clusterBudget P Q t)+U*error P)/(1-m/t)

theorem penaltyBudget_lower {m : ℝ} (hp : 0 < P) (hq : 0 < Q) (ht : 0 < t)
    (hm : 0 ≤ m) (hmt : m < t) (ha : 0 ≤ A) :
    3 ≤ penaltyBudget P Q t m A := by
  have h₁ : 0 < 1-m/t := sub_pos.mpr ((div_lt_one ht).mpr hmt)
  rw [penaltyBudget,le_div_iff₀ h₁]
  have hC := peak_lower.trans (W_le_C (budget_pos hp hq ht).le)
  linarith only [hC,mul_nonneg ha (error_pos hp).le,div_nonneg hm ht.le]

theorem penaltyBudget_sum {m : ℝ} (ht : 0 < t) (hmt : m < t) (h : Adjusted P Q F t m A) :
    ProfileBound P Q F (penaltyBudget P Q t m A) := by
  have h₁ : 0 < 1-m/t := sub_pos.mpr ((div_lt_one ht).mpr hmt)
  intro b
  rw [penaltyBudget,le_div_iff₀ h₁,mul_comm]
  exact h b

theorem penaltyBudget_le {m : ℝ} (hp : 0 < P) (_hq : 0 < Q) (ht : 0 < t)
    (hmt : m < t) (ha : 0 ≤ A) (N : ℕ) :
    (t-m)*((Q:ℝ)^(2-r)*penaltyBudget P Q t m A) ≤
      t*lambda P Q N t*(1+A*error P) := by
  have h₁ : 0 < 1-m/t := sub_pos.mpr ((div_lt_one ht).mpr hmt)
  have hc : Profile.C (clusterBudget P Q t)*(Q:ℝ)^(2-r) ≤ lambda P Q N t := le_max_right _ _
  have hV := lambda_scale P Q N ht.le
  have hh := mul_le_mul_of_nonneg_right hV (mul_nonneg ha (error_pos hp).le)
  have hv := mul_le_mul_of_nonneg_left (add_le_add hc hh) ht.le
  have he : t-m = t*(1-m/t) := by field_simp; ring
  rw [he,penaltyBudget,mul_assoc,mul_left_comm (1-m/t),mul_div_cancel₀ _ h₁.ne']
  linarith only [hv]

def focusedCost (A : ℝ) := compose A (18000*spanFactor)+9*middleCost

theorem focusedCost_pos (ha : 0 ≤ A) : 0 < focusedCost A :=
  add_pos_of_nonneg_of_pos (compose_nn ha (mul_nonneg (by norm_num) (zero_le_one.trans span_ge)))
    (mul_pos (by norm_num) middleCost_pos)

end KAM.III.Sharp
