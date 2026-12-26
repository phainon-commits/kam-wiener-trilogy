import KAM.III.PairHistoryBlocks
import KAM.II.JumpIsolated

noncomputable section
namespace KAM.III.History
open KAM.I Classical

def blocks : ℕ → Block
  | 0 => ⟨⟨1,1⟩,by simp [Valid],false⟩
  | i+1 => ⟨(blocks i).Q,(blocks i).Q_valid,!(blocks i).loud⟩

def words : ℕ → List ℕ
  | 0 => [1]
  | i+1 => words i ++ (blocks i).word

theorem words_length (n : ℕ) : n+1 ≤ (words n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    change n+1+1 ≤ (words n ++ (blocks n).word).length
    rw [List.length_append]
    have := (blocks n).word_nonempty
    omega

theorem words_extend {m n : ℕ} (hm : m ≤ n) :
    ∃ tail : List ℕ, words n = words m ++ tail := by
  induction n with
  | zero =>
    have h : m=0 := by omega
    subst m
    exact ⟨[],by simp⟩
  | succ n ih =>
    by_cases hn : m ≤ n
    · obtain ⟨tail,ht⟩ := ih hn
      exact ⟨tail++(blocks n).word,by simp [words,ht,List.append_assoc]⟩
    · have he : m=n+1 := by omega
      subst m
      exact ⟨[],by simp⟩

def historyDigit (i : ℕ) : ℕ := ((words (i+1))[i]?).getD 1

theorem historyDigit_get (m i : ℕ) (hi : i < (words m).length) :
    historyDigit i = (words m)[i] := by
  have hr : i < (words (i+1)).length := by have := words_length (i+1); omega
  unfold historyDigit
  rcases le_total m (i+1) with h|h
  · obtain ⟨a,ha⟩ := words_extend h
    simp [ha,List.getElem?_append_left hi,hi]
  · obtain ⟨a,ha⟩ := words_extend h
    simp [ha,hr,List.getElem_append_left]

theorem words_pos (m : ℕ) : ∀ d ∈ words m, 0 < d := by
  induction m with
  | zero => intro d hd; simp [words] at hd; subst d; decide
  | succ m ih =>
    intro d hd
    rcases List.mem_append.mp hd with ha|hb
    · exact ih d ha
    · exact (blocks m).word_pos d hb

theorem historyDigit_pos (i : ℕ) : 0 < historyDigit i := by
  have hi : i < (words (i+1)).length := by have := words_length (i+1); omega
  rw [historyDigit_get (i+1) i hi]
  exact words_pos _ _ (List.getElem_mem _)

theorem block_digit (j i : ℕ) (hi : i < (blocks j).word.length) :
    historyDigit ((words j).length+i) = (blocks j).word[i] := by
  have h : (words j).length+i < (words (j+1)).length := by
    change _ < (words j ++ (blocks j).word).length
    rw [List.length_append]
    omega
  have hr := historyDigit_get (j+1) ((words j).length+i) h
  simpa [words,List.getElem_append_right (Nat.le_add_right _ _)] using hr
theorem cf_applyWord {ω : ℝ} (hw : Irrational ω)
    (hR : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i)
    (a : List ℕ) (i : ℕ) (ha : ∀ j, ∀ hj : j < a.length, historyDigit (i+1+j)=a[j]'hj) :
    applyWord ⟨CF.den hw i,CF.den hw (i+1)⟩ a =
      ⟨CF.den hw (i+a.length),CF.den hw (i+1+a.length)⟩ := by
  induction a generalizing i with
  | nil => simp [applyWord]
  | cons d a ih =>
    have hD := ha 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at hD
    have hstep : advance d ⟨CF.den hw i,CF.den hw (i+1)⟩ =
        ⟨CF.den hw (i+1),CF.den hw (i+1+1)⟩ := by
      unfold advance
      rw [show i+1+1=i+2 by omega,hR,hD]
    change applyWord (advance d ⟨CF.den hw i,CF.den hw (i+1)⟩) a = _
    rw [hstep,ih (i+1)]
    · congr 1 <;> congr 1 <;> simp <;> omega
    · intro j hj
      have hx := ha (j+1) (by simpa using hj)
      change historyDigit (i+1+(j+1))=a[j] at hx
      rwa [show i+1+(j+1)=i+1+1+j by omega] at hx

theorem history_realized :
    ∃ ω : ℝ, ∃ hw : Irrational ω, CF.den hw 1 = 1 ∧
      (∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i) ∧
      ∀ j, (blocks j).before =
        ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩ := by
  obtain ⟨ω,hw,_,_,_,_,h₁,hR⟩ := KAM.II.Jump.realizes_digits historyDigit historyDigit_pos
  have hzero : historyDigit 0 = 1 := historyDigit_get 0 0 (by decide)
  rw [hzero] at h₁
  refine ⟨ω,hw,h₁,hR,?_⟩
  intro j
  induction j with
  | zero => simp [blocks,words,CF.den_zero,h₁]
  | succ j ih =>
    have hp : 1 ≤ (words j).length := (by omega : 1 ≤ j+1).trans (words_length j)
    have he : (words j).length-1+1=(words j).length := by omega
    have hh := cf_applyWord hw hR (blocks j).word ((words j).length-1) (by
      intro k hk
      rw [he]
      exact block_digit j k hk)
    rw [he,← ih,(blocks j).word_apply] at hh
    change (blocks j).Q = _
    rw [hh]
    simp only [words,List.length_append]
    congr 1
    congr 1
    omega

end KAM.III.History
