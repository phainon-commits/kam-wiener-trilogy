import KAM.III.FlowFast
import KAM.III.FlowTaylorPrices
import KAM.III.FlowSourceFive
import KAM.III.LatticeGainReal
import KAM.III.MomentExtra

/-! Passage from strip estimates on the difference to a real jet of the current. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f : X} {ξ ζ : Strip.Seq}

open KAM.III.Moment
variable {n : ℕ}

open KAM.III.Lattice


theorem backward_jet {u : Strip.Seq} {ρ : ℝ} (hr : 0 < ρ)
    (hz : Mem ρ (current ω u ξ)) (d : ℕ) (x : ℝ) :
    evalJet (source ω u ξ) d (x+ω) =
      evalJet (current ω u ξ) d (x+ω)-evalJet (current ω u ξ) d x := by
  let Z := current ω u ξ
  have hm := fourierJet_mem hr hz d
  have he : fourierJet d (translate (-ω) Z) = translate (-ω) (fourierJet d Z) := by
    funext k
    simp [fourierJet,Coeff.diagonal_apply,translate,mul_left_comm]
  unfold source evalJet
  rw [map_sub,he,hm.eval_sub (hm.translate_bound (-ω)).1 (by simpa using (half_pos hr).le),
    eval_translate,Complex.ofReal_add,Complex.ofReal_neg,add_neg_cancel_right,Complex.sub_re]

theorem jet_split {ρ : ℝ} {U : ℕ} (hr : 0 < ρ)
    (hf : Mem ρ ξ) (d : ℕ) (x : ℝ) :
    evalJet ξ d x = evalJet (keep U ξ) d x + evalJet (Lattice.drop U ξ) d x := by
  have hk := fourierJet_mem hr (restrict_set hf (multiples U)).1 d
  have hl := fourierJet_mem hr (restrict_set hf (off U)).1 d
  have he := hk.eval_add hl (by simpa using (half_pos hr).le : |(x:ℂ).im| ≤ ρ/2)
  change eval (fourierJet d (keep U ξ)+fourierJet d (Lattice.drop U ξ)) _ = _ at he
  rw [← map_add,Lattice.split] at he
  unfold evalJet
  rw [he,Complex.add_re]
  rfl

variable (s : Stage h C t j K L) (b : Threshold (h.P (j+1))) (g : Link ω t K L f ξ)
include s b g

theorem fifth_step (x : ℝ) :
    let V := (h.U (j+1):ℝ)
    let p := (h.P (j+1):ℝ)
    let Z := current ω (slowLift ω K f) ξ
    |evalJet Z 5 (x+ω)-evalJet Z 5 x| ≤ frequency V ^ 5 * (sourceFiveCost*High.gamma p t) := by
  intro V p Z
  have w := passage_of_stage s b
  have a := s.inputs b g
  rw [← backward_jet (reach_pos s.Lpos) (a.all.plain w.scale).1,evalJet,← jets_eq]
  have h₁ := (s.source_five g).2 (x+ω:ℝ) (by
    change |((↑(x+ω:ℝ)):ℂ).im| ≤ History.flowWidth L
    simpa using (History.flowWidth_pos s.Lpos).le)
  refine ((Complex.abs_re_le_norm _).trans h₁).trans ?_
  rw [mul_comm sourceFiveCost,mul_assoc]
  have hV : 0 < V := w.scale
  have he : High.H p ≤ frequency V :=
    (half_U h _).trans (mul_le_mul_of_nonneg_right (by linarith [Real.two_le_pi]) hV.le)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans s.Hpos) he 5)
    (mul_nonneg sourceFiveCost_pos.le (gamma_nn b.pos s.ht.le))

end KAM.III.Flow
