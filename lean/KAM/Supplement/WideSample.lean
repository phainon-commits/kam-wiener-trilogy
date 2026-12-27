import KAM.Supplement.WideSmall
import KAM.Supplement.CapFew

/-! Both displacement regimes for bounded and logarithmic early supports. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}

open KAM.III.Profile

theorem sample_large_upperR {C : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw)
    (reg : Shell.Regime ω 2 sp.γ C r) (s : ℕ) :
    ∀ᶠ j in atTop, ∀ (G : X) (L : ℕ),
      (sp.Q j:ℝ)/2 ≤ L → ‖G‖ ≤ rad (sp.P j) → few (sp.P j) s G →
      proj (cut (sp.P j)) G = G →
      (sp.P j:ℝ)^(-1.147:ℝ) ≤ jetA ω G (cut (sp.P j)) →
      sampleScore (sp.P j) (sp.Q j) L (axis ω r 0 G) < W := by
  obtain ⟨K,hk,hphys⟩ := physicalJetsR sp reg
  have he := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.002)).comp
    sp.p_top).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  filter_upwards [hphys,slope_windowR sp,he,sp.p_top.eventually
    (carrier_test s hk.le)] with j hj h he ht
  intro G L hl hg hf hn ha
  have hh := hj G hg
  simp only [hn] at hh
  exact sample_from_large (ht (sp.P j) rfl) he.le h hl hg hf hn ha
    hh.1.1 (Jet.unpack_real _ _).2 hh.2.1 hh.2.2

theorem sample_few_upperR {hw : Irrational ω} (sp : ReadyPairs hw) (s : ℕ) :
    caps ω sp.P sp.Q (fun j => few (sp.P j) s) (Zsharp s) := by
  obtain ⟨_,_,_,hr⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2) sp.γ_pos r
  have h := hr sp.data
  intro ε hε
  filter_upwards [sample_small_upperR sp h s hε,sample_large_upperR sp h s] with j hs hl
  intro G hg hf he L hL hL'
  rcases lt_or_ge (jetA ω G (cut (sp.P j))) ((sp.P j:ℝ)^(-1.147:ℝ)) with ha|ha
  · have hb := hs G L hL hL' hg hf.1 ha
    rw [he] at hb
    exact hb
  · exact (hl G L hL hg hf he ha).le.trans
      ((W_le_Zsharp s).trans (le_add_of_nonneg_right hε.le))

theorem sample_thin_upperR {hw : Irrational ω} (sp : ReadyPairs hw) :
    caps ω sp.P sp.Q (fun j => few (sp.P j) 0) W := by
  rw [← Zsharp_zero]
  exact sample_few_upperR sp 0

end KAM.Supplement
