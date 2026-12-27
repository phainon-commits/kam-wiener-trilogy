import KAM.Supplement.CapFew
import KAM.Supplement.CountEdges
import KAM.Supplement.ShiftRisk
import KAM.Supplement.ShiftApplication
import KAM.Supplement.ShiftPair

/-! Admissible test pairs and sample bounds on the original sequence. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

variable {hw : Irrational ω} (sp : SparsePairs hw)

theorem shift_law : shiftLaw ω sp.P sp.Q :=
  fun _ hd _ hz => shift_Zd_early_pairGap_eventually sp hd hz

theorem sparse_class_cap (s : ℕ) :
    caps ω sp.P sp.Q (fun _ => Sparse s) (Zsharp s) := by
  apply (sample_few_upper sp s).mono
  filter_upwards [fixed_count_eventually (Flow.p_top sp) s] with j hj
  intro G hg
  exact ⟨shift_lattice_of_sparse (SparsePairs.den_pos hw _) hg,
    count_sparse_mono (count_sparse_low (sp.P j) hg) hj⟩

theorem sparse_tests (s : ℕ) :
    testsBelow ω sp.P sp.Q (fun _ => Sparse s) (Zsharp s) :=
  fun _ hz => shift_Zsharp_pairGap_eventually sp hz _
    (fun _ => Eventually.of_forall fun _ _ _ h _ => h)

theorem few_tests (s : ℕ) :
    testsBelow ω sp.P sp.Q (fun j => few (sp.P j) s) (Zsharp s) :=
  fun _ hz => shift_few_pairGap_eventually sp hz

theorem zero_tests (ok : ℕ → X → Prop) (ho : ∀ j, ok j 0) :
    testsBelow ω sp.P sp.Q ok W := by
  intro x hx
  filter_upwards [shift_zero_pair_eventually sp hx] with j hj
  obtain ⟨f,g,hf,hg,hf',hg',hh⟩ := hj
  exact ⟨0,f,g,ho j,hf,hg,hf',hg',hh⟩

theorem zero_at_avoid :
    caps ω sp.P sp.Q (fun j G => Sparse 1 G ∧ early (sp.P j) (cut (sp.P j)) G) W :=
  single_avoiding_caps (Flow.p_top sp) (sample_thin_upper sp)

end KAM.Supplement
