import KAM.III.SharpCentered
import KAM.II.TransferActual
import KAM.III.PairBase

/-! An upper bound for a unit real column with the diagonal left unchanged. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

def transferCost (C J : ℝ) := outputFactor 0 * fullCost C (2*J)

theorem transferCost_pos (hc : 0 < C) (hj : 0 < J) : 0 < transferCost C J :=
  mul_pos (outputFactor_pos le_rfl) (fullCost_pos hc (by positivity))

theorem real_column {V : Strip.Seq}
    (g : Frame ω P Q L J M C (carrier (L:ℤ) u) (source L u) d)
    (p : Polar ω r 0 f L (response ω L u b) V)
    (hs : SmallTail P L (source L u) T)
    (hb : Total (thin L) P 4 b) (hn : 1/2 ≤ ‖b 0‖)
    (he : Total (thin L) P (16*T) (b-unit))
    (hg : Mem (thin L) (source L u)) (hd : Total (thin L) P T (D u)) (ht : T ≤ 1/40)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖column ω r 0 f (cosine L z hz)‖ ≤ charge r 0 L (diagonal ω P L (source L u) true) +
      transferCost C J*(T+T*projectedMass P L (carrier (L:ℤ) u)+(L:ℝ)/Q*M)*gain r P Q L := by
  let W := response ω L u b
  let Y := diagonal ω P L (source L u) true
  have hh := tiny_pos g.l
  obtain ⟨hd₀,hd₁⟩ := hd.strip
  obtain ⟨hh₀,hh₁⟩ := hd₀.restrict (show tiny L ≤ thin L by rw [thin_eq]; linarith)
  have hc := centered_sharp g hs hd.nn (by linarith) hb hn he hg true hh₀
    (by linarith) (hh₁.trans hd₁)
  have hn₀ : (W-Y) 0 = 0 := by
    rw [Pi.sub_apply,show W 0 = 0 from JacobiResponse_zero _ _ _ _,
      show Y 0 = 0 from diagonal_zero _ _ _ _ _,sub_zero]
  obtain ⟨hm,hq⟩ := charge_bound r le_rfl g.l hc.1 hn₀ hc.2
  have hadd := charge_sum (r := r) (z := W) L (g.diagonal_charge r le_rfl true).1 hm
    (fun i => by
      change ‖W i‖ ≤ ‖Y i‖ + ‖(W-Y) i‖
      rw [Pi.sub_apply]
      exact (le_of_eq (congrArg norm (show W i = Y i + (W i-Y i) by abel))).trans
        (norm_add_le _ _))
  refine (p.upper hadd.1 z hz).trans (hadd.2.trans (add_le_add le_rfl ?_))
  simp only [focus,spill,if_true,sub_zero] at hq
  exact hq.trans_eq (by unfold transferCost; ring)

end KAM.III.Sharp
