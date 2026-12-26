import KAM.II.ResidueSpacing

/-! Strict tails start at a genuine successor. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω τ γ r s A : ℝ} {N i j n : ℕ}

def LinearLaw (ω A : ℝ) (F : ℕ → ℝ → ℝ) : Prop :=
  ∃ t₀ C : ℝ, 0 < t₀ ∧ 0 < C ∧ ∀ N t, 0 < t → t ≤ t₀ →
    t*rho ω A N ≤ C*F N t ∧ F N t ≤ C*(t*rho ω A N)

namespace Fixed

def P (hw : Irrational ω) (n : ℕ) : ℝ := CF.den hw n
def Q (hw : Irrational ω) (n : ℕ) : ℝ := CF.den hw (n+1)
def D (hw : Irrational ω) (r : ℝ) (n : ℕ) := P hw n ^ (2-r) * Q hw n ^ 2
def T (hw : Irrational ω) (r : ℝ) (n : ℕ) := max 1 (D hw r n)
def cap (hw : Irrational ω) (r : ℝ) (n : ℕ) := ⨆ j : Fin (n+1), D hw r j.val
def star (hw : Irrational ω) (A : ℝ) (n : ℕ) :=
  ⨆ j : {j : ℕ // n < j}, (CF.pair hw j.val).W A
def cross (hw : Irrational ω) (A : ℝ) (n : ℕ) :=
  ((P hw n * Q hw n)^2 / star hw A n) ^ (1 / (A+2))
def test (hw : Irrational ω) (A r : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ n, cross hw A n * T hw r n ≤ B*(P hw n)^2

variable (hw : Irrational ω)

theorem Ppos (n : ℕ) : 0 < P hw n := (CF.pair hw n).qpos
theorem Qpos (n : ℕ) : 0 < Q hw n := (CF.pair hw n).Qpos
theorem Pge (n : ℕ) : 1 ≤ P hw n := by
  unfold P
  exact_mod_cast (CF.pair hw n).hq
theorem P_mono : Monotone (P hw) := fun _ _ h => Nat.cast_le.mpr (den_mono hw h)
theorem PQ (n : ℕ) : P hw n ≤ Q hw n := P_mono hw (Nat.le_succ n)
theorem Qge (n : ℕ) : 1 ≤ Q hw n := (Pge hw n).trans (PQ hw n)
theorem Dpos (r : ℝ) (n : ℕ) : 0 < D hw r n :=
  mul_pos (Real.rpow_pos_of_pos (Ppos hw n) _) (pow_pos (Qpos hw n) _)
theorem Tge (r : ℝ) (n : ℕ) : 1 ≤ T hw r n := le_max_left _ _
theorem D_le_T (r : ℝ) (n : ℕ) : D hw r n ≤ T hw r n := le_max_right _ _

end Fixed
end KAM.II
