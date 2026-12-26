import KAM.III.Params
import KAM.I.ConvergentScale

noncomputable section
namespace KAM.III
open KAM.I

/-- The denominator index of U is n; digit i takes q_i to q_(i+1).
The initial repeated denominator 1 is retained in the index convention. -/
structure SparsePairs {ω : ℝ} (hw : Irrational ω) where
  index : ℕ → ℕ
  first : 1 ≤ index 0
  separated : ∀ j, index j + 2 ≤ index (j+1)
  initial : CF.den hw 1 = 1
  firstJump : ∀ j, CF.den hw (index j + 1) =
    (CF.den hw (index j))^2 + CF.den hw (index j - 1)
  secondJump : ∀ j, CF.den hw (index j+2) =
    ⌊((CF.den hw (index j+1):ℕ):ℝ)^(18/25:ℝ)⌋₊ * CF.den hw (index j+1) +
      CF.den hw (index j)
  ordinary : ∀ i, 1 ≤ i → (∀ j, i ≠ index j ∧ i ≠ index j+1) →
    CF.den hw (i+1) = CF.den hw i + CF.den hw (i-1)
  delay : ∀ j, ((CF.den hw (index (j+1)):ℕ):ℝ)^(4-r) ≤
    ((CF.den hw (index j+2):ℕ):ℝ)^(2-r)

namespace SparsePairs
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)

def V (j : ℕ) : ℕ := CF.den hw (h.index j - 1)
def U (j : ℕ) : ℕ := CF.den hw (h.index j)
def P (j : ℕ) : ℕ := CF.den hw (h.index j + 1)
def Q (j : ℕ) : ℕ := CF.den hw (h.index j + 2)

theorem index_ge (j : ℕ) : 1+2*j ≤ h.index j := by
  induction j with
  | zero => simpa using h.first
  | succ j ih => have := h.separated j; omega

theorem P_eq (j : ℕ) : h.P j = (h.U j)^2 + h.V j := h.firstJump j

theorem Q_eq (j : ℕ) : h.Q j = ⌊(h.P j:ℝ)^(18/25:ℝ)⌋₊ * h.P j + h.U j :=
  h.secondJump j

theorem delay_eq (j : ℕ) : (h.U (j+1):ℝ)^(4-r) ≤ (h.Q j:ℝ)^(2-r) := h.delay j

end SparsePairs
end KAM.III
