import KAM.III.PairHistoryWord

noncomputable section
namespace KAM.III.History
open KAM.I Classical

def mu : ℝ := 0.0025
def dExponent : ℝ := 0.6625
def preExponent : ℝ := (1-mu)/dExponent
def wordExponent : ℝ := mu/dExponent

def floorDigit (x : ℕ) (e : ℝ) : ℕ := max 1 ⌊(x:ℝ)^e⌋₊

theorem floorDigit_pos (x : ℕ) (e : ℝ) : 0 < floorDigit x e :=
  Nat.zero_lt_one.trans_le (le_max_left _ _)

theorem floorDigit_exact {x : ℕ} (hx : 0 < x) {e : ℝ} (he : 0 ≤ e) :
    floorDigit x e = ⌊(x:ℝ)^e⌋₊ := by
  unfold floorDigit
  exact max_eq_right (Nat.floor_pos.mpr (Real.one_le_rpow (Nat.one_le_cast.mpr hx) he))

theorem floorDigit_le {x : ℕ} (hx : 0 < x) {e : ℝ} (he : e ≤ 1) :
    floorDigit x e ≤ x := by
  unfold floorDigit
  refine max_le hx ?_
  have hq := Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr hx : (1:ℝ)≤x) he
  exact Nat.cast_le.mp ((Nat.floor_le (by positivity : 0 ≤ (x:ℝ)^e)).trans hq)

theorem wait_available (v : DenState) (hv : Valid v) :
    ∃ n : ℕ, 1 ≤ n ∧ v.curr^100 ≤ (ordinary v n).curr := by
  refine ⟨v.curr^100+1,by omega,?_⟩
  have h := ordinary_growth hv (v.curr^100+1)
  omega

def waitLength (v : DenState) (hv : Valid v) : ℕ := Nat.find (wait_available v hv)

theorem waitLength_spec (v : DenState) (hv : Valid v) :
    1 ≤ waitLength v hv ∧ v.curr^100 ≤ (ordinary v (waitLength v hv)).curr :=
  Nat.find_spec (wait_available v hv)
theorem coeff_curr_succ (n : ℕ) : (coeff (n+1)).curr = (ordinary ⟨1,1⟩ n).curr := by
  have he (n : ℕ) : ordinary ⟨0,1⟩ (n+1) = ordinary ⟨1,1⟩ n := by
    induction n with
    | zero => rfl
    | succ n ih => change advance 1 (ordinary ⟨0,1⟩ (n+1)) = advance 1 (ordinary ⟨1,1⟩ n)
                   rw [ih]
  exact congrArg DenState.curr (he n)

theorem length_available (D : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ (D:ℝ)^wordExponent ≤ (coeff n).curr := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((D:ℝ)^wordExponent)
  refine ⟨n+1,by omega,hn.le.trans ?_⟩
  rw [coeff_curr_succ]
  exact Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (ordinary_growth (by simp [Valid] : Valid ⟨1,1⟩) n))

def slowLength (D : ℕ) : ℕ := Nat.find (length_available D)

theorem slowLength_spec (D : ℕ) :
    1 ≤ slowLength D ∧ (D:ℝ)^wordExponent ≤ (coeff (slowLength D)).curr :=
  Nat.find_spec (length_available D)

structure Block where
  before : DenState
  before_valid : Valid before
  loud : Bool

namespace Block

def wait (b : Block) := waitLength b.before b.before_valid
def B (b : Block) := ordinary b.before b.wait
def D (b : Block) := advance b.B.curr b.B
def E (b : Block) := advance (floorDigit b.D.curr (preExponent-1)) b.D

def slow (b : Block) : ℕ := if b.loud then slowLength b.D.curr else 0

def U (b : Block) := if b.loud then ordinary b.E b.slow else b.B
def P (b : Block) := advance b.U.curr b.U
def Q (b : Block) := advance (floorDigit b.P.curr (18/25)) b.P

def word (b : Block) : List ℕ :=
  (List.replicate b.wait 1 ++
    (if b.loud then [b.B.curr,floorDigit b.D.curr (preExponent-1)] ++ List.replicate b.slow 1 else [])) ++
    [b.U.curr,floorDigit b.P.curr (18/25)]

theorem B_valid (b : Block) : Valid b.B := ordinary_valid b.before_valid _
theorem D_valid (b : Block) : Valid b.D := b.B_valid.advance (b.B_valid.1.trans_le b.B_valid.2)
theorem E_valid (b : Block) : Valid b.E := b.D_valid.advance (floorDigit_pos _ _)
theorem U_valid (b : Block) : Valid b.U := by
  unfold U
  split
  · exact ordinary_valid b.E_valid _
  · exact b.B_valid
theorem P_valid (b : Block) : Valid b.P := b.U_valid.advance (b.U_valid.1.trans_le b.U_valid.2)
theorem Q_valid (b : Block) : Valid b.Q := b.P_valid.advance (floorDigit_pos _ _)

theorem word_apply (b : Block) : applyWord b.before b.word = b.Q := by
  unfold word
  rw [applyWord_append,applyWord_append,apply_ones]
  change applyWord (applyWord b.B _) _ = _
  cases he : b.loud
  · simp [he,applyWord,U,P,Q,advance]
  · simp only [if_true,applyWord_append,apply_ones]
    change applyWord (ordinary b.E b.slow) _ = _
    simp [Q,P,U,he,applyWord]

theorem word_pos (b : Block) : ∀ x ∈ b.word, 0 < x := by
  intro x hx
  cases he : b.loud <;>
    simp only [word,he,Bool.false_eq_true,if_false,if_true,List.mem_append,List.mem_replicate,
      List.mem_cons,List.mem_nil_iff,or_false] at hx
  · rcases hx with ⟨_,rfl⟩|rfl|rfl
    · decide
    · exact b.U_valid.1.trans_le b.U_valid.2
    · exact floorDigit_pos _ _
  · rcases hx with (⟨_,rfl⟩|((rfl|rfl)|⟨_,rfl⟩))|rfl|rfl
    · decide
    · exact b.B_valid.1.trans_le b.B_valid.2
    · exact floorDigit_pos _ _
    · decide
    · exact b.U_valid.1.trans_le b.U_valid.2
    · exact floorDigit_pos _ _

theorem word_nonempty (b : Block) : 2 ≤ b.word.length := by
  simp [word]; omega

end Block
end KAM.III.History
