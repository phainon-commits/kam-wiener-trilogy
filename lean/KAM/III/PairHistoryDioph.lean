import KAM.II.ResidueSpacing
import KAM.III.PairHistoryRealize

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip

def WordAdmissible (v : DenState) (a : List ℕ) : Prop :=
  ∀ i, ∀ hi : i < a.length, a[i]'hi ≤ (applyWord v (a.take i)).curr

theorem ones_admissible {v : DenState} (hv : Valid v) (n : ℕ) :
    WordAdmissible v (List.replicate n 1) := by
  intro i hi
  have hin : i≤ n := by simpa using Nat.le_of_lt hi
  have he : (List.replicate n 1).take i = List.replicate i 1 := by simp [List.take_replicate,min_eq_left hin]
  rw [he,apply_ones]
  have hh : (List.replicate n (1:ℕ))[i]=1 := by simp
  rw [hh]
  exact Nat.succ_le_of_lt ((ordinary_valid hv i).1.trans_le (ordinary_valid hv i).2)

theorem singleton_admissible (v : DenState) {d : ℕ} (hd : d≤ v.curr) : WordAdmissible v [d] := by
  intro i hi
  have he : i=0 := by simpa using hi
  subst i
  exact hd

theorem word_admissible_append {v : DenState} {a b : List ℕ}
    (ha : WordAdmissible v a) (hb : WordAdmissible (applyWord v a) b) :
    WordAdmissible v (a++b) := by
  intro i hi
  by_cases h : i<a.length
  · rw [List.getElem_append_left h,List.take_append_of_le_length h.le]
    exact ha i h
  · have h₁ : a.length≤ i := le_of_not_gt h
    have h₂ : i-a.length<b.length := by rw [List.length_append] at hi; omega
    rw [List.getElem_append_right h₁,List.take_append,List.take_of_length_le h₁,applyWord_append]
    exact hb _ h₂

theorem Block.admissible (b : Block) : WordAdmissible b.before b.word := by
  unfold Block.word
  apply word_admissible_append
  · apply word_admissible_append
    · exact ones_admissible b.before_valid b.wait
    · rw [apply_ones]
      change WordAdmissible b.B _
      cases he : b.loud
      · simp [WordAdmissible]
      · simp only [if_true]
        apply word_admissible_append
        · change WordAdmissible b.B ([b.B.curr]++[floorDigit b.D.curr (preExponent-1)])
          refine word_admissible_append (singleton_admissible _ le_rfl) (singleton_admissible _ ?_)
          exact floorDigit_le (b.D_valid.1.trans_le b.D_valid.2) (by norm_num [preExponent,mu,dExponent])
        · exact ones_admissible b.E_valid b.slow
  · have hu : applyWord b.before (List.replicate b.wait 1 ++
      (if b.loud then [b.B.curr,floorDigit b.D.curr (preExponent-1)] ++ List.replicate b.slow 1 else [])) = b.U := by
      rw [applyWord_append,apply_ones]
      cases he : b.loud
      · simp [Block.U,Block.B,he,applyWord]
      · simp only [he,if_true,applyWord_append,apply_ones,Block.U]
        rfl
    rw [hu]
    change WordAdmissible b.U ([b.U.curr]++[floorDigit b.P.curr (18/25)])
    refine word_admissible_append (singleton_admissible _ le_rfl) (singleton_admissible _ ?_)
    exact floorDigit_le (b.P_valid.1.trans_le b.P_valid.2) (by norm_num)

theorem history_index (i : ℕ) (hi : 1 ≤ i) :
    ∃ j, (words j).length ≤ i ∧ i < (words (j+1)).length := by
  have hex : ∃ j, i < (words (j+1)).length := ⟨i,by have := words_length (i+1); omega⟩
  let j := Nat.find hex
  refine ⟨j,?_,Nat.find_spec hex⟩
  cases he : j with
  | zero => simpa [words,he] using hi
  | succ n =>
    exact le_of_not_gt (Nat.find_min hex (show n<j by omega))

theorem history_digit_cap {ω : ℝ} (hw : Irrational ω)
    (hR : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i)
    (hB : ∀ j, (blocks j).before = ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩)
    (i : ℕ) (hi : 1 ≤ i) : historyDigit i ≤ CF.den hw i := by
  obtain ⟨j,hj,hj'⟩ := history_index i hi
  let b := blocks j
  let m := (words j).length
  let n := i-m
  have hm : 1 ≤ m := (by omega : 1 ≤ j+1).trans (words_length j)
  have he : m+n=i := Nat.add_sub_of_le hj
  have hn : n<b.word.length := by
    change i < (words j ++ (blocks j).word).length at hj'
    rw [List.length_append] at hj'
    change i < m+b.word.length at hj'
    omega
  have hword := b.admissible n hn
  have hh := cf_applyWord hw hR (b.word.take n) (m-1) (by
    intro a ha
    have ha' : a < b.word.length := by
      rw [List.length_take] at ha
      exact ha.trans_le (min_le_right _ _)
    rw [show m-1+1=m by omega,block_digit j a ha']
    simp [b])
  rw [show m-1+1=m by omega,← hB j] at hh
  have hc := congrArg DenState.curr hh
  simp only [List.length_take,min_eq_left hn.le,he] at hc
  rw [← he,block_digit j n hn]
  rw [he,← hc]
  exact hword

theorem history_dioph {ω : ℝ} (hw : Irrational ω) (h₁ : CF.den hw 1 = 1)
    (hR : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i)
    (hB : ∀ j, (blocks j).before = ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩) :
    dioph ω 2 1 := by
  apply KAM.II.Jump.dioph_of_successors hw (by norm_num)
  intro i
  cases i with
  | zero => rw [CF.den_zero,h₁]; norm_num
  | succ i =>
    have hc := history_digit_cap hw hR hB (i+1) (by omega)
    have hd := KAM.II.den_mono hw (Nat.le_succ i)
    have hp : 1 ≤ CF.den hw (i+1) := (CF.pair hw (i+1)).hq
    change CF.den hw i ≤ CF.den hw (i+1) at hd
    rw [show i.succ+1=i+2 by omega,hR,Real.rpow_two]
    exact_mod_cast (show historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i ≤
      2*(CF.den hw (i+1))^2 by
        have hh := Nat.mul_le_mul_right (CF.den hw (i+1)) hc
        have hg := Nat.le_mul_of_pos_left (CF.den hw (i+1)) hp
        rw [pow_two]
        omega)

end KAM.III.History
