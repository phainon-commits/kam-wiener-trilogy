import KAM.III.PairCubicMain

noncomputable section
namespace KAM.III.History
open KAM.I KAM.II Filter Topology

theorem uIndex_ge_length (j : ℕ) : (blocks j).onesLength ≤ uIndex j := by
  let b := blocks j
  cases he : b.loud <;>
    simp [Block.onesLength,uIndex,Block.toU,b,he,Nat.add_assoc]; omega

theorem final_ones (j i : ℕ)
    (hi : uIndex j-(blocks j).onesLength ≤ i) (hi' : i < uIndex j) :
    historyDigit i = 1 := by
  let b := blocks j
  cases he : b.loud
  · have hu : uIndex j=(words j).length+b.wait := by simp [uIndex,Block.toU,b,he]
    have hl : (blocks j).onesLength=b.wait := by simp [Block.onesLength,b,he]
    rw [hu,hl] at hi
    rw [hu] at hi'
    have hh : i=(words j).length+(i-(words j).length) := by omega
    rw [hh,wait_digit j _ (by change i-(words j).length < b.wait; omega)]
  · have hu : uIndex j=(words j).length+b.wait+2+b.slow := by
      simp [uIndex,Block.toU,b,he,Nat.add_assoc]; omega
    have hl : (blocks j).onesLength=b.slow := by simp [Block.onesLength,b,he]
    have hp : pastIndex j=(words j).length+b.wait+1 := by simp [pastIndex,b,he]
    rw [hu,hl] at hi
    apply history_digit_between j i _ hi'
    omega

theorem cubic_geometry :
    ∃ ω : ℝ, ∃ hw : Irrational ω, Assumptions ω 2 1 r 0 ∧
      CF.den hw 1=1 ∧
      (∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i) ∧
      (∀ j, (blocks j).before = ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩) ∧
      (∀ j, let b := blocks j
        CF.den hw (uIndex j-1)=b.U.prev ∧ CF.den hw (uIndex j)=b.U.curr ∧
        CF.den hw (uIndex j+1)=b.P.curr ∧ CF.den hw (uIndex j+2)=b.Q.curr ∧
        b.P.curr=b.U.curr^2+b.U.prev ∧
        b.Q.curr=⌊(b.P.curr:ℝ)^(18/25:ℝ)⌋₊*b.P.curr+b.U.curr ∧
        ∀ i, uIndex j-b.onesLength ≤ i → i < uIndex j → historyDigit i=1) ∧
      (∀ n, (blocks (2*n)).loud=false ∧ (blocks (2*n+1)).loud=true) ∧
      (∀ᶠ j in atTop, (mu/2)*Real.log (CF.den hw (uIndex j)) ≤ ((blocks j).onesLength:ℝ)) ∧
      Tendsto (fun j => (CF.den hw (uIndex j-1):ℝ)/CF.den hw (uIndex j)) atTop (𝓝 golden) := by
  obtain ⟨ω,hw,h₁,hR,hB⟩ := history_realized
  refine ⟨ω,hw,⟨hw,by norm_num,by norm_num,history_dioph hw h₁ hR hB,
    by norm_num [r],le_rfl,by norm_num [r]⟩,h₁,hR,hB,?_,fun n => ⟨blocks_even_quiet n,blocks_odd_loud n⟩,?_,?_⟩
  · intro j
    let b := blocks j
    have hU := block_U hw hR hB j
    obtain ⟨hP,hQ⟩ := block_PQ hw hR hB j
    have hf := floorDigit_exact (b.P_valid.1.trans_le b.P_valid.2) (by norm_num : (0:ℝ)≤18/25)
    refine ⟨(congrArg DenState.prev hU).symm,(congrArg DenState.curr hU).symm,
      hP.symm,hQ.symm,by simp [Block.P,advance,pow_two],?_,final_ones j⟩
    change floorDigit b.P.curr (18/25)*b.P.curr+b.U.curr=_
    rw [hf]
  · filter_upwards [ones_length_eventually] with j h
    have hh : (blocks j).U.curr = CF.den hw (uIndex j) := congrArg DenState.curr (block_U hw hR hB j)
    rw [← hh]
    exact h
  · convert block_ratio_tendsto using 1
    funext j
    unfold ratio
    rw [block_U hw hR hB j]

end KAM.III.History
