import KAM.III.CellChunk

/-! Summation of row bounds without dividing by the size of a possibly empty block. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow
variable {p M w l q r z : ℝ} {S R : Finset ℤ} {A H G B : ℝ → ℝ}

variable {ι : Type*} {T : Finset ι} {J : ι → Chunk U}


def average (T : Finset ι) (J : ι → Chunk U) (A H : ℝ → ℝ) (P D : ℕ) :=
  (∑ ν ∈ range D, ∑ i ∈ T, (J i).charge A H P ν)/D

def Valid (T : Finset ι) (J : ι → Chunk U) (p l w : ℝ) (G : ℝ → ℝ) (D : ℕ) :=
  (T.card:ℝ) ≤ p^(0.071933:ℝ) ∧ ∀ i ∈ T, (J i).valid p l w G D

theorem kept_total (s : Scale P U L l w) (hv : Valid T J P l w G D)
    (hd : 0 < D) (h : Signal P H G B) (ha : Weight A M) (R : Finset ℤ)
    (hE : average T J A H P D ≤ (P:ℝ)^(-w-0.00007)) :
    (∑ i ∈ T, (J i).keptMass A H G P R) ≤ (P:ℝ)^(max 0 (l-alpha) - 0.00003) := by
  let p := (P:ℝ)
  let e := rowExp l w+0.430002
  let f := fun i => (J i).keptMass A H G P R
  have hp := s.toLarge
  have h₁ : (∑ i ∈ T, f i)^2 ≤ (T.card:ℝ)*∑ i ∈ T, (f i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) f
  have h₂ : p*(∑ i ∈ T, (f i)^2) ≤ p^e*average T J A H P D := by
    unfold average
    rw [sum_comm,Finset.sum_div,mul_sum,mul_sum]
    exact sum_le_sum fun i hi => (J i).mean_energy s (hv.2 i hi) hd h ha R
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg hp.pos.le _))
  rw [← Real.rpow_add hp.pos] at h₃
  have h₄ : p*(∑ i ∈ T, f i)^2 ≤ p^(0.071933+(e+(-w-0.00007))) := by
    refine (mul_le_mul_of_nonneg_left h₁ hp.pos.le).trans ?_
    rw [mul_left_comm,Real.rpow_add hp.pos]
    exact mul_le_mul hv.1 h₃ (mul_nonneg hp.pos.le (sum_nonneg fun i _ => sq_nonneg _))
      (Real.rpow_nonneg hp.pos.le _)
  have hr := Real.rpow_pos_of_pos hp.pos (max 0 (l-alpha)-0.00003)
  apply le_of_sq_le_sq _ hr.le
  apply (mul_le_mul_iff_right₀ hp.pos).mp
  refine h₄.trans ?_
  rw [← Real.rpow_mul_natCast hp.pos.le,show (P:ℝ)*((P:ℝ)^((max 0 (l-alpha)-0.00003)*(2:ℕ))) =
    (P:ℝ)^(1+(max 0 (l-alpha)-0.00003)*(2:ℕ)) by rw [Real.rpow_add hp.pos,Real.rpow_one]]
  exact hp.raise (by unfold e rowExp; push_cast; linarith [le_max_right (0:ℝ) (l-alpha),le_max_left (0:ℝ) (l-alpha)])

end KAM.III.Cells
