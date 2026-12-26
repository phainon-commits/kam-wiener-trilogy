import KAM.III.PairLoudParameterBounds

noncomputable section
namespace KAM.III.History
open Loud

namespace Block

/-- Integer chart data with the designated rounded parameter of the lift. -/
def loudCenters (b : Block) (hq : b.loud=true) (A : ℝ) : LoudPhase.CenterData :=
  LoudPhase.Block.centers b hq (LoudPhase.chooseH A b.U.curr)

theorem loudCenters_P (b : Block) (hq : b.loud=true) (A : ℝ) :
    (b.loudCenters hq A).P = b.P.curr :=
  LoudPhase.Block.centers_P b hq _

theorem loudCenters_h (b : Block) (hq : b.loud=true) (A : ℝ) :
    0 ≤ (b.loudCenters hq A).h ∧ (b.loudCenters hq A).h ≤ (b.loudCenters hq A).m := by
  have hh (n : ℕ) : (coeff n).prev ≤ (coeff n).curr := by
    cases n with
    | zero => decide
    | succ n =>
      change (coeff n).curr ≤ 1*(coeff n).curr+(coeff n).prev
      omega
  exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr (hh b.slow)⟩

end Block
end KAM.III.History
