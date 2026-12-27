import KAM.Supplement.Defs
import KAM.II.ColumnCarrier

/-! Physical score on the first family of sampled rows. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

def sampleScore (P Q L : ℕ) (u : Strip.Seq) : ℝ :=
  ∑' j : ℤ, Profile.w j * ‖carrier (L:ℤ) u ((Q:ℤ) + j * (P:ℤ))‖

end KAM.Supplement
