import KAM.I.FormalBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Basic

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

/-- The individual independent label introduced at stage i. -/
def label : (n : ℕ) → Fin n → Jet ℂ n
  | 0, i => Fin.elim0 i
  | n+1, i =>
    Fin.lastCases (motive := fun _ => TrivSqZeroExt (Jet ℂ n) (Jet ℂ n))
      (TrivSqZeroExt.inr 1) (fun j => TrivSqZeroExt.inl (label n j)) i

/-- Scalar inclusion into one additional independent label. -/
def liftLabel (n : ℕ) : Jet ℂ n →+* Jet ℂ (n+1) :=
  TrivSqZeroExt.inlHom (Jet ℂ n) (Jet ℂ n)

@[simp] theorem label_last (n : ℕ) :
    label (n+1) (Fin.last n) = TrivSqZeroExt.inr 1 := by
  simp only [label, Fin.lastCases_last]
  rfl

@[simp] theorem label_castSucc (n : ℕ) (j : Fin n) :
    label (n+1) j.castSucc = liftLabel n (label n j) := by
  rw [label, Fin.lastCases_castSucc]
  rfl

theorem label_last_sq (n : ℕ) : label (n+1) (Fin.last n) * label (n+1) (Fin.last n) = 0 := by
  rw [label_last]
  exact independent_label_square_zero n 1

theorem label_body (n : ℕ) (j : Fin n) : bodyScalar n (label n j) = 0 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [label_last]
      change bodyScalar n 0 = 0
      exact map_zero _
    · rw [label_castSucc]
      change bodyScalar n (label n i) = 0
      exact ih i

@[simp] theorem embedScalar_liftLabel (n : ℕ) (x : ℂ) :
    liftLabel n (embedScalar n x) = embedScalar (n+1) x := rfl

@[simp] theorem bodyScalar_liftLabel (n : ℕ) (x : Jet ℂ n) :
    bodyScalar (n+1) (liftLabel n x) = bodyScalar n x := rfl

/-- Pure Fourier force wave with its independent labels; repeated spatial
frequencies retain distinct indices. -/
noncomputable def wave (n : ℕ) (k : Fin n → ℤ) (i : Fin n) : Modes (Jet ℂ n) :=
  AddMonoidAlgebra.single (k i) (label n i)

theorem wave_castSucc (n : ℕ) (k : Fin (n+1) → ℤ) (i : Fin n) :
    wave (n+1) k i.castSucc =
      scalarMap (liftLabel n) (wave n (fun j => k j.castSucc) i) := by
  rw [wave,wave,scalarMap_single,label_castSucc]


theorem label_sq (n : ℕ) (i : Fin n) : label n i*label n i=0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases (label_last_sq n) (fun j => ?_) i
    rw [label_castSucc, ← map_mul, ih j, map_zero]

end KAM.I.Coeff.Laurent

