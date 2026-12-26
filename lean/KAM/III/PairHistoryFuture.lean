import KAM.III.PairHistoryTail

noncomputable section
namespace KAM.III.History
open KAM.I KAM.II

theorem words_length_succ (j : ℕ) : (words (j+1)).length = uIndex j+2 := by
  change (words j ++ (blocks j).word).length = _
  rw [List.length_append,(blocks j).word_eq,List.length_append]
  simp [uIndex,Nat.add_assoc]

theorem wait_digit (j s : ℕ) (hs : s < (blocks j).wait) :
    historyDigit ((words j).length+s) = 1 := by
  have hb : s < (List.replicate (blocks j).wait (1:ℕ)).length := by simpa using hs
  have ha : s < (blocks j).toU.length := by rw [Block.toU,List.length_append]; omega
  have ha' : s < (blocks j).word.length := by rw [(blocks j).word_eq,List.length_append]; omega
  rw [block_digit j s ha']
  let b := blocks j
  let a := List.replicate b.wait 1
  let mid := if b.loud then [b.B.curr,floorDigit b.D.curr (preExponent-1)] ++
    List.replicate b.slow 1 else []
  have he : s < (a++mid).length := by rw [List.length_append]; exact hb.trans_le (Nat.le_add_right _ _)
  change ((a++mid)++[b.U.curr,floorDigit b.P.curr (18/25)])[s]'(by
    rw [List.length_append]; exact he.trans_le (Nat.le_add_right _ _)) = 1
  rw [List.getElem_append_left he,List.getElem_append_left hb]
  simp
theorem wait_realized {ω : ℝ} (hw : Irrational ω)
    (hR : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i)
    (hB : ∀ j, (blocks j).before =
      ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩)
    (j : ℕ) :
    (blocks j).B.curr = CF.den hw ((words j).length+(blocks j).wait) := by
  let b := blocks j
  let a := List.replicate b.wait 1
  let z := (if b.loud then [b.B.curr,floorDigit b.D.curr (preExponent-1)] ++
    List.replicate b.slow 1 else []) ++ [b.U.curr,floorDigit b.P.curr (18/25)]
  have ha : b.word=a++z := by simp only [Block.word,a,z,List.append_assoc]
  have hh := block_prefix hw hR hB j a z ha
  rw [apply_ones] at hh
  have he := congrArg DenState.curr hh
  simpa only [Block.B,a,List.length_replicate] using he

theorem history_step_bound {ω : ℝ} (hw : Irrational ω)
    (hR : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i)
    (hB : ∀ j, (blocks j).before =
      ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩)
    {i : ℕ} (hi : 1 ≤ i) :
    (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ)^(2:ℝ) := by
  have hc := history_digit_cap hw hR hB i hi
  have hd := den_mono hw (Nat.sub_le i 1)
  have he := hR (i-1)
  rw [show i-1+1=i by omega,show i-1+2=i+1 by omega] at he
  rw [he,Real.rpow_two]
  exact_mod_cast (show historyDigit i*CF.den hw i+CF.den hw (i-1) ≤
      2*(CF.den hw i)^2 by
    have hh := Nat.mul_le_mul_right (CF.den hw i) hc
    have hp : 1 ≤ CF.den hw i := (CF.pair hw i).hq
    have hg := Nat.le_mul_of_pos_left (CF.den hw i) hp
    rw [pow_two]
    omega)

theorem history_future {ω : ℝ} (hw : Irrational ω)
    (hR : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i)
    (hB : ∀ j, (blocks j).before =
      ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩)
    (j : ℕ) : ∀ i, uIndex j+1 < i →
      (CF.pair hw i).W r ≤ 4*(Fixed.Q hw (uIndex j+1))^(2-r) := by
  intro i hi
  have hq : uIndex j+2 ≤ i := by omega
  have hstart : (words (j+1)).length ≤ i := by rwa [words_length_succ]
  let b := blocks (j+1)
  apply delayed_future_row hw hi
  by_cases h : i < (words (j+1)).length+b.wait
  · left
    have hd : historyDigit i = 1 := by
      have he : (words (j+1)).length+(i-(words (j+1)).length)=i := Nat.add_sub_of_le hstart
      rw [← he,wait_digit (j+1) _ (by change i-(words (j+1)).length < b.wait; omega)]
    have he := hR (i-1)
    rw [show i-1+1=i by omega,show i-1+2=i+1 by omega,hd,one_mul] at he
    rw [he,Nat.cast_add,two_mul]
    exact add_le_add le_rfl (Nat.cast_le.mpr (den_mono hw (Nat.sub_le i 1)))
  · right
    refine ⟨?_,history_step_bound hw hR hB (by omega)⟩
    have hcap := b.wait_bound.1
    have hbefore := congrArg DenState.curr (hB (j+1))
    change b.before.curr = CF.den hw ((words (j+1)).length) at hbefore
    rw [hbefore,words_length_succ,wait_realized hw hR hB] at hcap
    exact hcap.trans (Nat.cast_le.mpr (den_mono hw (le_of_not_gt h)))

end KAM.III.History
