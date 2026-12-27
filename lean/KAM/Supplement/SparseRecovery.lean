import KAM.Supplement.SparseInputs
import KAM.Supplement.VarOne

/-! The sparse and logarithmic laws after the central estimate has been supplied. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

variable {hw : Irrational ω} (sp : SparsePairs hw)

theorem theorem_few_of_transfer (ht : transferLaw ω sp.P sp.Q (fun _ => 0)) (s : ℕ) :
    riskLimit ω sp.P sp.Q (fun _ => Sparse s) (Zsharp s) ∧
    riskLimit ω sp.P sp.Q (fun j => few (sp.P j) s) (Zsharp s) := by
  have hl := lower_sparse sp
  exact ⟨recover_const ht hl (W_le_Zsharp s) (fun _ => KAM.II.sparse_zero s)
      (sparse_class_cap sp s) (sparse_tests sp s),
    recover_const ht hl (W_le_Zsharp s) (fun j => few_zero (sp.P j) _)
      (sample_few_upper sp s) (few_tests sp s)⟩

theorem theorem_single_of_transfer (ht : transferLaw ω sp.P sp.Q (fun _ => 0)) :
    riskLimit ω sp.P sp.Q (fun _ => Sparse 1) (Zd 1) ∧
    riskLimit ω sp.P sp.Q
      (fun j G => Sparse 1 G ∧ early (sp.P j) (cut (sp.P j)) G) W := by
  rw [← Zsharp_one_eq_Zd_one]
  have hn (j : ℕ) : Sparse 1 (0:X) ∧ early (sp.P j) (cut (sp.P j)) 0 :=
    ⟨KAM.II.sparse_zero _,early_zero _ _⟩
  exact ⟨(theorem_few_of_transfer sp ht 1).1,
    recover_const ht (lower_sparse sp) le_rfl hn (zero_at_avoid sp) (zero_tests sp _ hn)⟩

theorem logarithmic_of_transfer (ht : transferLaw ω sp.P sp.Q (fun _ => 0)) :
    (∀ z : ℝ, W < z → z < Zd 1 →
      logarithmic ω sp.P sp.Q (fun j => sp.P j-1) z) ∧
    (∀ z : ℝ, W < z → z < Profile.K →
      logarithmic ω sp.P sp.Q (fun j => cut (sp.P j)) z) :=
  ⟨fun _ h => log_first (Flow.p_top sp) (shift_law sp) (lower_sparse sp)
      (log_obstruction ht (sample_thin_upper sp) h),
    fun _ h => log_last (Flow.p_top sp) (shift_law sp) (lower_sparse sp)
      (log_obstruction ht (sample_thin_upper sp) h)⟩

end KAM.Supplement
