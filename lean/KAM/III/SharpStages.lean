import KAM.III.SharpScaleQ
import KAM.III.SharpLabelScale
import KAM.III.ProfileTransitionResonantPhase

/-! The three integer cutoffs used for the finite transition. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile Filter

def start (P : ℕ) := ⌊(P:ℝ)^(0.98:ℝ)⌋₊
def depth (P : ℕ) := ⌊(P:ℝ)^(0.001:ℝ)⌋₊
def stop (P : ℕ) := depth P * P

def decay (P : ℕ) := (P:ℝ)^(-0.005:ℝ)
def unitScale (P Q : ℕ) := (Q:ℝ)^2 * (P:ℝ)^(-r)

theorem decay_pos (hp : 0 < P) : 0 < decay P := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp) _

theorem unitScale_pos (hp : 0 < P) (hq : 0 < Q) : 0 < unitScale P Q := by
  unfold unitScale
  positivity

theorem depth_pos (hp : 0 < P) : 0 < depth P :=
  Nat.floor_pos.mpr (Real.one_le_rpow (Nat.one_le_cast.mpr hp) (by norm_num))

theorem depth_bounds (hp : 0 < P) :
    (P:ℝ)^(0.001:ℝ)/2 ≤ depth P ∧ (depth P:ℝ) ≤ (P:ℝ)^(0.001:ℝ) := by
  have hl : 1 ≤ (depth P:ℝ) := Nat.one_le_cast.mpr (depth_pos hp)
  refine ⟨?_,Nat.floor_le (by positivity)⟩
  have hh : (P:ℝ)^(0.001:ℝ) < (depth P:ℝ)+1 := Nat.lt_floor_add_one _
  linarith

theorem start_bounds (hp : 0 < P) : 0 < start P ∧ start P ≤ stop P := by
  have h₀ : 1 ≤ (P:ℝ) := Nat.one_le_cast.mpr hp
  refine ⟨Nat.floor_pos.mpr (Real.one_le_rpow h₀ (by norm_num)),?_⟩
  have hs : start P ≤ P := Nat.cast_le (α:=ℝ) |>.mp
    ((Nat.floor_le (by positivity : 0 ≤ (P:ℝ)^(0.98:ℝ))).trans
      (Real.rpow_le_self_of_one_le h₀ (by norm_num)))
  exact hs.trans (le_mul_of_one_le_left (Nat.zero_le _) (depth_pos hp))

theorem stop_pos (hp : 0 < P) : 0 < stop P := Nat.mul_pos (depth_pos hp) hp

theorem stop_bound (hp : 0 < P) : (stop P:ℝ) ≤ (P:ℝ)^(1.001:ℝ) := by
  rw [stop,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (depth_bounds hp).2 (Nat.cast_nonneg P)).trans_eq
    (by rw [← Real.rpow_add_one (by positivity)]; norm_num)

theorem observed (hp : 1 < P) (hk : (P:ℝ)^(1.1:ℝ) ≤ (N:ℝ)+1) : stop P ≤ N := by
  have hp' : 1 < (P:ℝ) := by exact_mod_cast hp
  have hh := (stop_bound (zero_lt_one.trans hp)).trans_lt
    ((Real.rpow_lt_rpow_of_exponent_lt hp' (by norm_num : (1.001:ℝ) < 1.1)).trans_le hk)
  have : stop P < N+1 := by exact_mod_cast hh
  omega

structure Stages (h : SparsePairs hw) (j : ℕ) : Prop where
  big : 2 ≤ (h.P j:ℝ)
  power : 2 < (h.P j:ℝ)^(0.004:ℝ)
  small : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024

variable {h : SparsePairs hw}

theorem Stages.half (a : Stages h j) : (stop (h.P j):ℝ) ≤ (h.Q j:ℝ)/2 := by
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  have hroom := (scale_room h j a.small).space
  change 8*(h.P j:ℝ)*(h.P j:ℝ)^(0.04:ℝ) ≤ (h.Q j:ℝ)*(h.P j:ℝ)^(-0.01:ℝ) at hroom
  have hv := (depth_bounds hp).2.trans (Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr hp) (by norm_num : (0.001:ℝ) ≤ 0.04))
  rw [stop,Nat.cast_mul]
  linarith only [hroom,mul_le_mul_of_nonneg_left a.small (Nat.cast_nonneg (h.Q j)),
    mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (h.P j)),Nat.cast_nonneg (α:=ℝ) (h.Q j)]

theorem Stages.stop_le (a : Stages h j) : stop (h.P j) ≤ h.Q j :=
  Nat.cast_le (α:=ℝ) |>.mp (by linarith [a.half,Nat.cast_nonneg (α:=ℝ) (h.Q j)])

theorem stages_late (h : SparsePairs hw) : ∀ᶠ j in Filter.atTop, Stages h j := by
  have h₁ := (Flow.p_top h).eventually (Filter.eventually_ge_atTop (2:ℝ))
  have h₂ := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.004)).comp (Flow.p_top h)).eventually
    (Filter.eventually_gt_atTop (2:ℝ))
  have h₃ := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.01)).comp (Flow.p_top h)).eventually
    (eventually_le_nhds (by norm_num : (0:ℝ)<1/1024))
  filter_upwards [h₁,h₂,h₃] with j h₁' h₂' h₃'
  exact ⟨h₁',h₂',h₃'⟩

end KAM.III.Sharp
