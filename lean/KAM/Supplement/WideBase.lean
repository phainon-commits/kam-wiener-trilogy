import KAM.III.PairBase

/-! Sparse pairs with bounded delay and an unrestricted finite prefix. -/
noncomputable section
namespace KAM.III

open KAM.I Filter

/-- The denominator index of the first large digit of pair `j` is `index j`. -/
structure WidePairs {ω : ℝ} (hw : Irrational ω) where
  index : ℕ → ℕ
  first : 1 ≤ index 0
  separated : ∀ j, index j + 2 ≤ index (j+1)
  firstJump : ∀ j, CF.den hw (index j+1) =
    (CF.den hw (index j))^2 + CF.den hw (index j-1)
  secondJump : ∀ j, CF.den hw (index j+2) =
    ⌊(CF.den hw (index j+1):ℝ)^(18/25:ℝ)⌋₊ * CF.den hw (index j+1) +
      CF.den hw (index j)
  ordinary : ∀ i, index 0 ≤ i → (∀ j, i ≠ index j ∧ i ≠ index j+1) →
    CF.den hw (i+1) = CF.den hw i + CF.den hw (i-1)
  delay : ∃ M : ℝ, ∀ j, (CF.den hw (index (j+1)):ℝ)^(4-r) ≤
    M*(CF.den hw (index j+2):ℝ)^(2-r)

namespace WidePairs

variable {ω : ℝ} {hw : Irrational ω} (h : WidePairs hw)

def V (j : ℕ) : ℕ := CF.den hw (h.index j-1)
def U (j : ℕ) : ℕ := CF.den hw (h.index j)
def P (j : ℕ) : ℕ := CF.den hw (h.index j+1)
def Q (j : ℕ) : ℕ := CF.den hw (h.index j+2)

theorem index_ge (j : ℕ) : 1+2*j ≤ h.index j := by
  induction j with
  | zero => simpa using h.first
  | succ j ih => have := h.separated j; omega

theorem index_mono : Monotone h.index := monotone_nat_of_le_succ fun j =>
  (Nat.le_add_right _ 2).trans (h.separated j)

theorem P_eq (j : ℕ) : h.P j = (h.U j)^2 + h.V j := h.firstJump j

theorem Q_eq (j : ℕ) : h.Q j = ⌊(h.P j:ℝ)^(18/25:ℝ)⌋₊*h.P j+h.U j :=
  h.secondJump j

/-- Drop finitely many pairs while retaining the rotation and all denominator indices. -/
def drop (n : ℕ) : WidePairs hw where
  index j := h.index (j+n)
  first := by simpa using h.first.trans (h.index_mono (Nat.zero_le n))
  separated j := by simpa only [Nat.add_right_comm] using h.separated (j+n)
  firstJump j := h.firstJump (j+n)
  secondJump j := h.secondJump (j+n)
  ordinary i hi ho := by
    have hi' : h.index 0 ≤ i := (h.index_mono (Nat.zero_le n)).trans (by simpa using hi)
    apply h.ordinary i hi'
    intro a
    by_cases ha : n ≤ a
    · simpa only [Nat.sub_add_cancel ha] using ho (a-n)
    · have he := (h.separated a).trans (h.index_mono (show a+1 ≤ n by omega))
      simp only [zero_add] at hi
      exact ⟨by omega,by omega⟩
  delay := by
    obtain ⟨M,hM⟩ := h.delay
    exact ⟨M,fun j => by simpa only [Nat.add_right_comm] using hM (j+n)⟩

@[simp] theorem drop_index (n j : ℕ) : (h.drop n).index j = h.index (j+n) := rfl
@[simp] theorem drop_V (n j : ℕ) : (h.drop n).V j = h.V (j+n) := rfl
@[simp] theorem drop_U (n j : ℕ) : (h.drop n).U j = h.U (j+n) := rfl
@[simp] theorem drop_P (n j : ℕ) : (h.drop n).P j = h.P (j+n) := rfl
@[simp] theorem drop_Q (n j : ℕ) : (h.drop n).Q j = h.Q (j+n) := rfl

end WidePairs

/-- The uniform finite-prefix and delay constant is absorbed by a small power after a shift. -/
structure ReadyPairs {ω : ℝ} (hw : Irrational ω) extends WidePairs hw where
  H : ℝ
  H_ge : 1 ≤ H
  H_small : ∀ j, H ≤ (CF.den hw (index j+1):ℝ)^(0.0000001:ℝ)
  successor_cap : ∀ i, (CF.den hw (i+1):ℝ) ≤ 2*H*(CF.den hw i:ℝ)^(2:ℝ)
  successor_split : ∀ i, (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ)^(2:ℝ) ∨
    (CF.den hw (i+1):ℝ) ≤ H
  delayBound : ∀ j, (CF.den hw (index (j+1)):ℝ)^(4-r) ≤
    H*(CF.den hw (index j+2):ℝ)^(2-r)

namespace ReadyPairs

variable {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)

abbrev V (j : ℕ) : ℕ := h.toWidePairs.V j
abbrev U (j : ℕ) : ℕ := h.toWidePairs.U j
abbrev P (j : ℕ) : ℕ := h.toWidePairs.P j
abbrev Q (j : ℕ) : ℕ := h.toWidePairs.Q j

def γ : ℝ := h.H⁻¹

theorem γ_pos : 0 < h.γ := inv_pos.mpr (zero_lt_one.trans_le h.H_ge)

theorem γ_le : h.γ ≤ 1 := (inv_le_one₀ (zero_lt_one.trans_le h.H_ge)).2 h.H_ge

theorem index_ge (j : ℕ) : 1+2*j ≤ h.index j := h.toWidePairs.index_ge j

theorem index_mono : Monotone h.index := h.toWidePairs.index_mono

theorem P_eq (j : ℕ) : h.P j = (h.U j)^2+h.V j := h.toWidePairs.P_eq j

theorem Q_eq (j : ℕ) : h.Q j = ⌊(h.P j:ℝ)^(18/25:ℝ)⌋₊*h.P j+h.U j :=
  h.toWidePairs.Q_eq j

theorem delay_eq (j : ℕ) : (h.U (j+1):ℝ)^(4-r) ≤ h.H*(h.Q j:ℝ)^(2-r) :=
  h.delayBound j

theorem den_pos (hw : Irrational ω) (i : ℕ) : 1 ≤ CF.den hw i := (CF.pair hw i).hq

end ReadyPairs

end KAM.III
