import KAM.Supplement.BandReadyScore
import KAM.Supplement.JumpOffset

/-! The fixed bandwidth estimate on the full range of admissible observations. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


theorem ready_band_law {hw : Irrational ω} (h : ReadyPairs hw) : bandLaw ω h.P h.Q := by
  obtain ⟨_,_,_,hr⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2) h.γ_pos r
  intro d
  obtain ⟨C,hC,hb⟩ := sample_band_upperR h (hr h.data) d
  refine ⟨C,hC,fun ε he => ?_⟩
  filter_upwards [hb ε he] with j hj
  intro m hm G hg ho hx L hl hu
  exact hj m hm G L hl hu hg ho hx

end KAM.Supplement
