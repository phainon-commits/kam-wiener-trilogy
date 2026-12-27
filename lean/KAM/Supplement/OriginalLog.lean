import KAM.Supplement.SparseRecovery
import KAM.Supplement.CountGrowth
import KAM.III.PaperCentral

/-! The two logarithmic thresholds and actual sparse recovery on the original sequence. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

variable {hw : Irrational ω} (sp : SparsePairs hw)

theorem original_transfer : transferLaw ω sp.P sp.Q (fun _ => 0) := by
  intro z hz ε he
  exact transfer_sparse sp (lem_paper_central sp).thin hz he

theorem original_sparse_recovery (s : ℕ) :
    riskLimit ω sp.P sp.Q (fun _ => Sparse s) (Zsharp s) ∧
    riskLimit ω sp.P sp.Q (fun j => few (sp.P j) s) (Zsharp s) :=
  theorem_few_of_transfer sp (original_transfer sp) s

theorem original_single_recovery :
    riskLimit ω sp.P sp.Q (fun _ => Sparse 1) (Zd 1) ∧
    riskLimit ω sp.P sp.Q
      (fun j G => Sparse 1 G ∧ early (sp.P j) (cut (sp.P j)) G) W :=
  theorem_single_of_transfer sp (original_transfer sp)

theorem original_unrestricted_recovery :
    riskLimit ω sp.P sp.Q (fun _ _ => True) Profile.K :=
  recover_const (original_transfer sp) (lower_sparse sp)
    ((W_le_Zd 1).trans (Zd_le_K _)) (fun _ => trivial) (caps_all_sparse sp _)
    (unrestricted_tests (Flow.p_top sp) (shift_law sp))

theorem original_logarithmic_threshold :
    (∀ z : ℝ, W < z → z < Zd 1 →
      logarithmic ω sp.P sp.Q (fun j => sp.P j-1) z) ∧
    (∀ z : ℝ, W < z → z < Profile.K →
      logarithmic ω sp.P sp.Q (fun j => cut (sp.P j)) z) :=
  logarithmic_of_transfer sp (original_transfer sp)

theorem original_logarithmic_obstruction {z : ℝ} (hz : W < z) :
    obstruction ω sp.P sp.Q z :=
  log_obstruction (original_transfer sp) (sample_thin_upper sp) hz

end KAM.Supplement
