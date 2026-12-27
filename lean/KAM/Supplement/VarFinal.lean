import KAM.Supplement.VarAttain
import KAM.Supplement.SparseOsc

noncomputable section
namespace KAM.Supplement

open KAM.III.Profile

theorem Zsharp_attained (s : ℕ) :
    ∃ (b : ℤ) (p : Phase), sparse s p ∧ B b p = Zsharp s :=
  Zsharp_attained_of_sparseOsc sparseOsc s

theorem Zsharp_strictMono : StrictMono Zsharp :=
  Zsharp_strictMono_of_sparseOsc sparseOsc

end KAM.Supplement
