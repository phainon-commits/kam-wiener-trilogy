import KAM.Supplement.CapFull
import KAM.Supplement.LargeScore
import KAM.Supplement.BandSmallScore

/-! Uniform physical score bounds after splitting at the exact displacement threshold. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

theorem sample_few_upper {hw : Irrational ω} (sp : SparsePairs hw) (s : ℕ) :
    caps ω sp.P sp.Q (fun j => few (sp.P j) s) (Zsharp s) := by
  obtain ⟨_,_,_,hr⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 1) r
  have h := hr sp.data
  intro ε hε
  filter_upwards [sample_small_upper sp h s hε,sample_large_upper sp h s] with j hs hl
  intro G hg hf he L hL hL'
  rcases lt_or_ge (jetA ω G (cut (sp.P j))) ((sp.P j:ℝ)^(-1.147:ℝ)) with ha|ha
  · have hb := hs G L hL hL' hg hf.1 ha
    rw [he] at hb
    exact hb
  · exact (hl G L hL hg hf he ha).le.trans
      ((W_le_Zsharp s).trans (le_add_of_nonneg_right hε.le))

theorem sample_thin_upper {hw : Irrational ω} (sp : SparsePairs hw) :
    caps ω sp.P sp.Q (fun j => few (sp.P j) 0) W := by
  rw [← Zsharp_zero]
  exact sample_few_upper sp 0

end KAM.Supplement
