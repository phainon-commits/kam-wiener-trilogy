import KAM.III.PairHistoryPast
import KAM.III.PairQuietReturns

noncomputable section
namespace KAM.III.History
open KAM.I KAM.II

theorem Realization.loud_B_index {ω : ℝ} {hw : Irrational ω} (h : Realization hw)
    (j : ℕ) (hq : (blocks j).loud = true) :
    (blocks j).B.curr = CF.den hw ((words j).length+(blocks j).wait) := by
  let b := blocks j
  let front := List.replicate b.wait 1
  let tail := [b.B.curr,floorDigit b.D.curr (preExponent-1)] ++ List.replicate b.slow 1 ++
    [b.U.curr,floorDigit b.P.curr (18/25)]
  have he : b.word=front++tail := by simp [Block.word,front,tail,b,hq,List.append_assoc]
  have hh := congrArg DenState.curr (block_prefix hw h.recurrence h.before j front tail he)
  change (applyWord b.before front).curr=CF.den hw ((words j).length+front.length) at hh
  simpa only [front,List.length_replicate,apply_ones,b,Block.B] using hh

theorem Realization.loud_E_index {ω : ℝ} {hw : Irrational ω} (h : Realization hw)
    (j : ℕ) (hq : (blocks j).loud = true) :
    (blocks j).E.curr = CF.den hw ((words j).length+(blocks j).wait+2) := by
  let b := blocks j
  let front := List.replicate b.wait 1 ++ [b.B.curr,floorDigit b.D.curr (preExponent-1)]
  let tail := List.replicate b.slow 1 ++ [b.U.curr,floorDigit b.P.curr (18/25)]
  have he : b.word=front++tail := by simp [Block.word,front,tail,b,hq,List.append_assoc]
  have hh := congrArg DenState.curr (block_prefix hw h.recurrence h.before j front tail he)
  change (applyWord b.before front).curr=CF.den hw ((words j).length+front.length) at hh
  rw [show applyWord b.before front=b.E by rw [applyWord_append,apply_ones]; rfl] at hh
  simpa [front,b,Nat.add_assoc] using hh

theorem PairError_left_lower {ω : ℝ} (u : CF.Pair ω) :
    1/(2*(u.Q:ℝ)) ≤ |(u.q:ℝ)*ω-u.p| := by
  have H := congrArg abs u.left
  have hs : |(u.ε:ℝ)|=1 := by exact_mod_cast u.sign
  rw [abs_mul,hs,one_mul,abs_of_pos u.xp] at H
  rw [H,div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) u.Qpos)]
  have hh : (u.q:ℝ) ≤ u.Q := Nat.cast_le.mpr u.hQ
  nlinarith only [u.x_lower,mul_le_mul_of_nonneg_right hh u.xp.le]

end KAM.III.History
