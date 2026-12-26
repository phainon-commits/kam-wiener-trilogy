import KAM.II.Envelope
import KAM.II.TransferData
import KAM.II.EffectiveBase
import KAM.II.RecoveryColumn
import KAM.II.LiftBase

/-! Observation predicates and the one-residue functional. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip
open Wiener (X proj)

def OneMode (q : ℕ) (g : X) : Prop :=
  ∀ j : ℕ, 0 < j → g.val j ≠ 0 → j = q

theorem oneMode_zero (q : ℕ) : OneMode q 0 := by simp [OneMode]

theorem OneMode.sparse {q : ℕ} {g : X} (h : OneMode q g) : Sparse 1 g :=
  ⟨{q},by simp,fun j hj hn => Finset.mem_singleton.mpr (h j hj hn)⟩

namespace Window
variable {ω : ℝ} {N : ℕ} (w : Window ω N)

def projection (r s : ℝ) (ok : X → Prop) (t : ℝ) :=
  sSup (insert (rho ω (r-s) N)
    {z : ℝ | ∃ g : X, ∃ L : ℕ, Recovery.observed (proj N) ok t g ∧ N < L ∧ L ≤ w.Q ∧
      z = (1-‖g‖/t) * gain (r-s) w.P w.Q L *
        projectedMass w.P L (carrier (L:ℤ) (axis ω r s g))})

end Window
end KAM.II
