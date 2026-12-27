import KAM.Supplement.JumpInputs

/-! Returning from a prepared tail to the original rotation without changing its observations. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.II Profile Filter
open KAM.Supplement

variable {ω : ℝ} {hw : Irrational ω}

/-- The original digit prescription is a bounded-delay history. -/
def SparsePairs.wide (s : SparsePairs hw) : WidePairs hw where
  index := s.index
  first := s.first
  separated := s.separated
  firstJump := s.firstJump
  secondJump := s.secondJump
  ordinary := fun i hi => s.ordinary i (s.first.trans hi)
  delay := ⟨1,fun j => by rw [one_mul]; exact s.delay j⟩

namespace WidePairs

variable (h : WidePairs hw)

/-- The actual delayed row relative to the reference scale. -/
def delayRatio (j : ℕ) : ℝ := (h.U (j+1):ℝ)^(4-r)/(h.Q j:ℝ)^(2-r)

theorem drop_delayRatio (n j : ℕ) : (h.drop n).delayRatio j = h.delayRatio (j+n) := by
  simp only [delayRatio,drop_U,drop_Q,Nat.add_right_comm j 1 n]

theorem of_ready
    (test : ∀ k : ReadyPairs hw, JumpInputs ω k.P k.Q k.toWidePairs.delayRatio) :
    JumpInputs ω h.P h.Q h.delayRatio := by
  obtain ⟨n,k,hk⟩ := h.exists_ready
  apply JumpInputs.of_offset (n := n)
  have he : JumpInputs ω k.toWidePairs.P k.toWidePairs.Q k.toWidePairs.delayRatio := test k
  rw [hk,show (h.drop n).delayRatio = fun j => h.delayRatio (j+n) from
    funext (h.drop_delayRatio n)] at he
  exact he

theorem ceiling_of_original (h₁ : ∀ᶠ j in atTop, h.delayRatio j ≤ 1) :
    ∀ᶠ j in atTop, h.delayRatio j ≤ W :=
  h₁.mono (fun _ hj => hj.trans ((by norm_num : (1:ℝ) ≤ 6.85).trans peak_lower))

end WidePairs

theorem SparsePairs.wide_delay (s : SparsePairs hw) :
    ∀ᶠ j in atTop, s.wide.delayRatio j ≤ 1 := by
  refine Eventually.of_forall fun j => ?_
  have hq : 0 < (s.Q j:ℝ) := Nat.cast_pos.mpr (WidePairs.den_pos hw _)
  change (s.U (j+1):ℝ)^(4-r)/(s.Q j:ℝ)^(2-r) ≤ 1
  exact (div_le_one (by positivity)).2 (s.delay_eq j)

end KAM.III
