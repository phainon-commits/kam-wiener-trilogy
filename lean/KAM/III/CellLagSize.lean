import KAM.III.CellCover
import KAM.III.RationalSlowClass

/-! The lag windows of all eight classes fit into a single block. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow
variable {p M w l q r z : ℝ} {S R : Finset ℤ} {A H G B : ℝ → ℝ}

variable {ι : Type*} {T : Finset ι} {J : ι → Chunk U}

variable {C δ t : ℝ} {ν : ℕ} {I : Arc U}


theorem class_power (i : Fin 8) :
    0.016 ≤ (paperClassBounds i).2.2 ∧ (paperClassBounds i).2.2 ≤ 0.146 := by
  fin_cases i <;> norm_num [paperClassBounds]

theorem slow_lag_size (s : Scale P U L l w) (i : Fin 8) :
    (P:ℝ)^(0.015:ℝ) ≤ slowLag P l i ∧ slowLag P l i ≤ width P ∧
      (slowLag P l i:ℝ) ≤ (P:ℝ)^(0.156:ℝ) := by
  let p := (P:ℝ)
  let a := (paperClassBounds i).2.2+max 0 (alpha-l)
  have hp := s.toLarge
  have h : 0.016 ≤ a ∧ a ≤ 0.156 := by
    unfold a
    obtain ⟨h₁,h₂⟩ := class_power i
    constructor
    · linarith [le_max_left 0 (alpha-l)]
    refine add_le_of_le_sub_left (max_le ?_ ?_)
    · linarith
    have h₃ := s.lower
    unfold alpha
    unfold b₀ at h₃
    linarith
  have hd : 1 ≤ (⌊p^a⌋₊:ℝ) := Nat.one_le_cast.mpr
    (Nat.floor_pos.mpr (Real.one_le_rpow hp.one (by linarith : (0:ℝ) ≤ a)))
  refine ⟨?_,Nat.floor_mono (hp.raise (show a ≤ 0.43 by linarith)),
    (Nat.floor_le (Real.rpow_nonneg hp.pos.le _)).trans (hp.raise h.2)⟩
  have hl : 2*p^(0.015:ℝ) ≤ p^a :=
    ((hp.two.mul (hp.power _)).relax (by unfold fee; linarith)).le
  change p^(0.015:ℝ) ≤ (⌊p^a⌋₊:ℝ)
  linarith [Nat.lt_floor_add_one (p^a)]

end KAM.III.Cells
