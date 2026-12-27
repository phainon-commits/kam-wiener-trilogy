import KAM.Supplement.ExtendCentral
import KAM.Supplement.BroadTransfer
import KAM.Supplement.WideSample
import KAM.Supplement.WideLower
import KAM.Supplement.JumpOffset

/-! Assembly of the estimates on a prepared tail. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


variable {hw : Irrational ω}

theorem input_ready_of_band (h : ReadyPairs hw) (hb : bandLaw ω h.P h.Q) :
    JumpInputs ω h.P h.Q h.toWidePairs.delayRatio := by
  obtain ⟨C,_,_,hr⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2) h.γ_pos r
  have reg := hr h.data
  exact ⟨h.p_top,transfer_ready h (central_ready h).thinR,lower_lawR h,delayTestsR h,
    (fun ok => caps_all h.p_top h.data reg ok),sample_few_upperR h,sparse_testsR h,
    few_testsR h,zero_testsR h,shift_lawR h,hb⟩

end KAM.Supplement
