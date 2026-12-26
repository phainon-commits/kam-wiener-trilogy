import KAM.III.PairHistoryDioph
import KAM.III.PairHistoryLength

noncomputable section
namespace KAM.III.History
open KAM.I

def Block.toU (b : Block) : List ℕ :=
  List.replicate b.wait 1 ++
    (if b.loud then [b.B.curr,floorDigit b.D.curr (preExponent-1)] ++ List.replicate b.slow 1 else [])

theorem Block.word_eq (b : Block) :
    b.word = b.toU ++ [b.U.curr,floorDigit b.P.curr (18/25)] := rfl

theorem Block.apply_toU (b : Block) : applyWord b.before b.toU = b.U := by
  rw [Block.toU,applyWord_append,apply_ones]
  change applyWord b.B _ = _
  cases h : b.loud
  · simp [h,applyWord,Block.U]
  · simp only [if_true,applyWord_append,apply_ones]
    change ordinary b.E b.slow = b.U
    simp [Block.U,h]

theorem block_prefix {ω : ℝ} (hw : Irrational ω)
    (hR : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i)
    (hB : ∀ j, (blocks j).before = ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩)
    (j : ℕ) (a z : List ℕ) (ha : (blocks j).word=a++z) :
    applyWord (blocks j).before a =
      ⟨CF.den hw ((words j).length-1+a.length),CF.den hw ((words j).length+a.length)⟩ := by
  have hp : 1 ≤ (words j).length := (by omega : 1 ≤ j+1).trans (words_length j)
  have he : (words j).length-1+1=(words j).length := by omega
  rw [hB]
  have hh := cf_applyWord hw hR a ((words j).length-1) (by
    intro k hk
    rw [he,block_digit j k (by rw [ha,List.length_append]; omega)]
    simp only [ha,List.getElem_append_left hk])
  rwa [he] at hh

def uIndex (j : ℕ) : ℕ := (words j).length+(blocks j).toU.length

theorem block_U {ω : ℝ} (hw : Irrational ω)
    (hR : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i)
    (hB : ∀ j, (blocks j).before = ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩)
    (j : ℕ) : (blocks j).U = ⟨CF.den hw (uIndex j-1),CF.den hw (uIndex j)⟩ := by
  have hh := block_prefix hw hR hB j _ _ (blocks j).word_eq
  rw [(blocks j).apply_toU] at hh
  unfold uIndex
  have hp : 1 ≤ (words j).length := (by omega : 1 ≤ j+1).trans (words_length j)
  rwa [show (words j).length-1+(blocks j).toU.length =
    (words j).length+(blocks j).toU.length-1 by omega] at hh

theorem block_digits_UP (j : ℕ) :
    historyDigit (uIndex j)=(blocks j).U.curr ∧
      historyDigit (uIndex j+1)=floorDigit (blocks j).P.curr (18/25) := by
  have he := (blocks j).word_eq
  have h₁ : (blocks j).toU.length < (blocks j).word.length := by
    rw [he,List.length_append]; simp
  have h₂ : (blocks j).toU.length+1 < (blocks j).word.length := by
    rw [he,List.length_append]; simp
  refine ⟨?_,?_⟩
  · rw [uIndex,block_digit j _ h₁]
    simp [he,List.getElem_append_right]
  · rw [uIndex,Nat.add_assoc,block_digit j _ h₂]
    simp [he,List.getElem_append_right]

theorem block_PQ {ω : ℝ} (hw : Irrational ω)
    (hR : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i)
    (hB : ∀ j, (blocks j).before = ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩)
    (j : ℕ) : (blocks j).P.curr = CF.den hw (uIndex j+1) ∧
      (blocks j).Q.curr = CF.den hw (uIndex j+2) := by
  have he := block_U hw hR hB j
  have hU : 1 ≤ uIndex j := by unfold uIndex; have := words_length j; omega
  have hV : (blocks j).U.prev = CF.den hw (uIndex j-1) := congrArg DenState.prev he
  have hc : (blocks j).U.curr = CF.den hw (uIndex j) := congrArg DenState.curr he
  obtain ⟨hd,hd'⟩ := block_digits_UP j
  have hp : (blocks j).P.curr = CF.den hw (uIndex j+1) := by
    change (blocks j).U.curr*(blocks j).U.curr+(blocks j).U.prev = _
    have hh := hR (uIndex j-1)
    rwa [show uIndex j-1+2=uIndex j+1 by omega,show uIndex j-1+1=uIndex j by omega,
      hd,← hc,← hV,eq_comm] at hh
  refine ⟨hp,?_⟩
  change floorDigit (blocks j).P.curr (18/25)*(blocks j).P.curr+(blocks j).U.curr = _
  rw [hp,hc,hR (uIndex j),hd',← hp]

end KAM.III.History
