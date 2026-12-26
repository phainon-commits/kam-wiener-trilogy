import KAM.III.LedgerRationalClass
import KAM.III.RationalClassGrid

noncomputable section
namespace KAM.III
open Polynomial Set Finset

def slowThresholds (p : ℝ) : Finset ℝ :=
  {p^(-(0.016:ℝ)),p^(-(0.009:ℝ)),p^(0:ℝ),p^(0.01:ℝ),p^(0.02:ℝ),p^(0.03:ℝ),p^(0.04:ℝ)}

def slowClassOf (p x : ℝ) : Fin 8 :=
  if x ≤ p^(-(0.016:ℝ)) then 0 else
  if x ≤ p^(-(0.009:ℝ)) then 1 else
  if x ≤ p^(0:ℝ) then 2 else
  if x ≤ p^(0.01:ℝ) then 3 else
  if x ≤ p^(0.02:ℝ) then 4 else
  if x ≤ p^(0.03:ℝ) then 5 else
  if x ≤ p^(0.04:ℝ) then 6 else 7

def slowClass (p : ℝ) (b : ℝ[X]) (U : ℕ) (n : ℤ) : Fin 8 :=
  slowClassOf p |b.eval ((n:ℝ)/U)|

def slowLag (p l : ℝ) (i : Fin 8) : ℕ :=
  ⌊p^((paperClassBounds i).2.2+max 0 (alpha-l))⌋₊

theorem slowClassOf_bounds (p x : ℝ) :
    let i := slowClassOf p x
    (i ≠ 0 → p^((paperClassBounds i).1) < x) ∧
      (i ≠ 7 → x ≤ p^((paperClassBounds i).2.1)) := by
  dsimp only
  unfold slowClassOf
  split_ifs <;> norm_num [paperClassBounds, Fin.ext_iff] at * <;> aesop

theorem slowClass_bounds (p : ℝ) (b : ℝ[X]) (U : ℕ) (n : ℤ) :
    let i := slowClass p b U n
    (i ≠ 0 → p^((paperClassBounds i).1) < |b.eval ((n:ℝ)/U)|) ∧
      (i ≠ 7 → |b.eval ((n:ℝ)/U)| ≤ p^((paperClassBounds i).2.1)) :=
  slowClassOf_bounds p |b.eval ((n:ℝ)/U)|

theorem slowClassOf_congr {p x y : ℝ}
    (h : ∀ t ∈ slowThresholds p, x ≤ t ↔ y ≤ t) :
    slowClassOf p x=slowClassOf p y := by
  have H₁ := propext (h (p^(-(0.016:ℝ))) (by simp [slowThresholds]))
  have H₂ := propext (h (p^(-(0.009:ℝ))) (by simp [slowThresholds]))
  have H₃ := propext (h (p^(0:ℝ)) (by simp [slowThresholds]))
  have H₄ := propext (h (p^(0.01:ℝ)) (by simp [slowThresholds]))
  have H₅ := propext (h (p^(0.02:ℝ)) (by simp [slowThresholds]))
  have H₆ := propext (h (p^(0.03:ℝ)) (by simp [slowThresholds]))
  have H₇ := propext (h (p^(0.04:ℝ)) (by simp [slowThresholds]))
  unfold slowClassOf
  simp only [H₁,H₂,H₃,H₄,H₅,H₆,H₇]

theorem slowClassOf_constant {p : ℝ} {b : ℝ[X]} {a c x y : ℝ}
    (h : ∀ t ∈ Icc a c, t ∉ rationalClassCuts b (slowThresholds p))
    (hx : x ∈ Icc a c) (hy : y ∈ Icc a c) :
    slowClassOf p |b.eval x| = slowClassOf p |b.eval y| :=
  slowClassOf_congr (rationalClassCuts_constant h hx hy)

theorem slowLag_spec {p l : ℝ} (hp : 1 ≤ p) (i : Fin 8) :
    let d := (paperClassBounds i).2.2+max 0 (alpha-l)
    0 < slowLag p l i ∧ p^d/2 ≤ (slowLag p l i:ℝ) ∧ (slowLag p l i:ℝ) ≤ p^d := by
  have h : (0.016:ℝ) ≤ (paperClassBounds i).2.2 := by fin_cases i <;> norm_num [paperClassBounds]
  exact signed_floor_budget (Real.one_le_rpow hp (by linarith [le_max_left 0 (alpha-l)]))

end KAM.III
