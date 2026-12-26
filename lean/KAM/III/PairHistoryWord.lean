import KAM.III.PairHistoryRatio
import KAM.II.JumpRealize

noncomputable section
namespace KAM.III.History
open KAM.I

structure DenState where
  prev : ℕ
  curr : ℕ

def advance (d : ℕ) (v : DenState) : DenState := ⟨v.curr,d*v.curr+v.prev⟩

def ordinary (v : DenState) : ℕ → DenState
  | 0 => v
  | n+1 => advance 1 (ordinary v n)

def Valid (v : DenState) : Prop := 0 < v.prev ∧ v.prev ≤ v.curr

theorem Valid.advance {v : DenState} (hv : Valid v) {d : ℕ} (hd : 0 < d) :
    Valid (advance d v) := by
  refine ⟨hv.1.trans_le hv.2,?_⟩
  exact (Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_right _ _)

theorem ordinary_valid {v : DenState} (hv : Valid v) (n : ℕ) : Valid (ordinary v n) := by
  induction n with
  | zero => exact hv
  | succ n ih => exact ih.advance (by decide)

theorem ordinary_growth {v : DenState} (hv : Valid v) (n : ℕ) :
    v.curr+n ≤ (ordinary v n).curr := by
  induction n with
  | zero => simp [ordinary]
  | succ n ih =>
    have hp := (ordinary_valid hv n).1
    change v.curr+(n+1) ≤ 1*(ordinary v n).curr+(ordinary v n).prev
    omega

def applyWord (v : DenState) (a : List ℕ) : DenState := a.foldl (fun u d => advance d u) v

theorem applyWord_append (v : DenState) (a b : List ℕ) :
    applyWord v (a++b) = applyWord (applyWord v a) b := by simp [applyWord,List.foldl_append]

theorem apply_ones (v : DenState) (n : ℕ) :
    applyWord v (List.replicate n 1) = ordinary v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show List.replicate (n+1) 1 = List.replicate n 1 ++ [1] by simp [List.replicate_add],
      applyWord_append,ih]
    rfl

def coeff (n : ℕ) : DenState := ordinary ⟨0,1⟩ n
def coeff' (n : ℕ) : DenState := ordinary ⟨1,0⟩ n

theorem ordinary_formula (v : DenState) (n : ℕ) :
    (ordinary v n).curr = (coeff n).curr*v.curr+(coeff' n).curr*v.prev ∧
      (ordinary v n).prev = (coeff n).prev*v.curr+(coeff' n).prev*v.prev := by
  induction n with
  | zero => simp [ordinary,coeff,coeff']
  | succ n ih =>
    change 1*(ordinary v n).curr+(ordinary v n).prev = _ ∧ (ordinary v n).curr = _
    refine ⟨?_,ih.1⟩
    change _ = (1*(coeff n).curr+(coeff n).prev)*v.curr+
      (1*(coeff' n).curr+(coeff' n).prev)*v.prev
    rw [ih.1,ih.2]
    ring

theorem coeff_order (n : ℕ) :
    (coeff' n).curr ≤ (coeff n).curr ∧ (coeff' n).prev ≤ (coeff n).prev ∨ n=0 := by
  cases n with
  | zero => exact Or.inr rfl
  | succ n =>
    left
    induction n with
    | zero => decide
    | succ n ih =>
      constructor
      · exact add_le_add (Nat.mul_le_mul_left 1 ih.1) ih.2
      · exact ih.1

end KAM.III.History
