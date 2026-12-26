import KAM.III.PairHistoryCurvature

noncomputable section
namespace KAM.III.History
open KAM.I KAM.II

def pastIndex (j : ℕ) : ℕ :=
  if (blocks j).loud then (words j).length+(blocks j).wait+1 else (words j).length

theorem past_index_le_U (j : ℕ) : pastIndex j ≤ uIndex j := by
  let b := blocks j
  cases he : b.loud
  · simp [pastIndex,uIndex,b,he]
  · simp [pastIndex,uIndex,b,he,Block.toU]

theorem loud_D_realized {ω : ℝ} (hw : Irrational ω)
    (hR : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i)
    (hB : ∀ j, (blocks j).before =
      ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩)
    (j : ℕ) (h : (blocks j).loud = true) :
    (blocks j).D.curr = CF.den hw (pastIndex j) := by
  let b := blocks j
  let a := List.replicate b.wait 1 ++ [b.B.curr]
  let z := [floorDigit b.D.curr (preExponent-1)] ++ List.replicate b.slow 1 ++
    [b.U.curr,floorDigit b.P.curr (18/25)]
  have he : b.word=a++z := by simp [Block.word,a,z,b,h,List.append_assoc]
  have hh := congrArg DenState.curr (block_prefix hw hR hB j a z he)
  change (applyWord b.before a).curr=CF.den hw ((words j).length+a.length) at hh
  rw [show applyWord b.before a=b.D by rw [applyWord_append,apply_ones]; rfl] at hh
  simpa [a,b,pastIndex,h,Nat.add_assoc] using hh

theorem history_past_bound {ω : ℝ} (hw : Irrational ω)
    (hR : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i)
    (hB : ∀ j, (blocks j).before =
      ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩)
    (j : ℕ) :
    (CF.den hw (pastIndex j):ℝ) ≤ 2*((blocks j).P.curr:ℝ)^(0.33125:ℝ) := by
  let b := blocks j
  cases he : b.loud
  · have hb := congrArg DenState.curr (hB j)
    change b.before.curr = CF.den hw ((words j).length) at hb
    have hI : pastIndex j=(words j).length := by simp [pastIndex,b,he]
    rw [hI,← hb]
    have hp : 1 ≤ (b.P.curr:ℝ) := Nat.one_le_cast.mpr (b.P_valid.1.trans_le b.P_valid.2)
    exact b.previous_bound.trans ((Real.rpow_le_rpow_of_exponent_le hp
      (by norm_num : (0.005:ℝ)≤0.33125)).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
  · rw [← loud_D_realized hw hR hB j he]
    exact b.loud_past_bound he

theorem history_digit_between (j i : ℕ)
    (hi₁ : pastIndex j < i) (hi₂ : i < uIndex j) :
    historyDigit i = 1 := by
  let b := blocks j
  cases he : b.loud
  · have hh : uIndex j=(words j).length+b.wait := by simp [uIndex,Block.toU,b,he]
    have hp : pastIndex j=(words j).length := by simp [pastIndex,b,he]
    rw [hh] at hi₂
    rw [hp] at hi₁
    have h : (words j).length+(i-(words j).length)=i := Nat.add_sub_of_le hi₁.le
    rw [← h,wait_digit j _ (by change i-(words j).length < b.wait; omega)]
  · let s := i-((words j).length+b.wait+2)
    have hh : uIndex j=(words j).length+b.wait+2+b.slow := by
      simp [uIndex,Block.toU,b,he,Nat.add_assoc]; omega
    have hp : pastIndex j=(words j).length+b.wait+1 := by simp [pastIndex,b,he]
    rw [hh] at hi₂
    rw [hp] at hi₁
    have hs : s<b.slow := by unfold s; omega
    have h : (words j).length+(b.wait+2+s)=i := by unfold s; omega
    have hz : b.wait+2+s < b.word.length := by
      rw [b.word_eq]
      simp [Block.toU,he,List.length_append]
      omega
    rw [← h,block_digit j _ hz]
    let a := List.replicate b.wait 1 ++ [b.B.curr,floorDigit b.D.curr (preExponent-1)]
    let ones := List.replicate b.slow (1:ℕ)
    let tail := [b.U.curr,floorDigit b.P.curr (18/25)]
    have hword : b.word=a++(ones++tail) :=
      by simp [Block.word,a,ones,tail,he,List.append_assoc]
    have ha : a.length=b.wait+2 := by simp [a]
    have ho : b.word[b.wait+2+s]? = some 1 := by
      rw [hword,List.getElem?_append_right (by rw [ha]; omega)]
      rw [show b.wait+2+s-a.length=s by omega,List.getElem?_append_left (by simpa [ones] using hs)]
      simp [ones,hs]
    simpa [hz] using ho
theorem history_ordinary_between {ω : ℝ} (hw : Irrational ω)
    (hR : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i)
    {j i : ℕ} (hi₁ : pastIndex j < i) (hi₂ : i < uIndex j) :
    (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ) := by
  have hp : 1 ≤ pastIndex j := by
    unfold pastIndex
    have := words_length j
    split <;> omega
  have hi : 1 ≤ i := by omega
  have hh := hR (i-1)
  rw [show i-1+2=i+1 by omega,show i-1+1=i by omega,
    history_digit_between j i hi₁ hi₂,one_mul] at hh
  rw [hh,Nat.cast_add,two_mul]
  exact add_le_add le_rfl (Nat.cast_le.mpr (den_mono hw (Nat.sub_le i 1)))

end KAM.III.History
