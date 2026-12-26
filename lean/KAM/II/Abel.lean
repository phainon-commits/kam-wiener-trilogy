import KAM.II.Base

/-! A finite summation by parts with a capped reciprocal test.
The constant term of the mass bound is charged only once. -/
noncomputable section
namespace KAM.II.Abel

def cap (b D : ℝ) (n : ℕ) := min b (D/((n:ℝ)+1))

variable {ι : Type*} {S : Finset ι} {d : ι → ℕ} {w : ι → ℝ}
variable {b D R C : ℝ}

theorem cap_drop (b : ℝ) (hD : 0 ≤ D) (n : ℕ) :
    0 ≤ cap b D n-cap b D (n+1) ∧
      ((n:ℝ)+1)^2*(cap b D n-cap b D (n+1)) ≤ D := by
  let x := (n:ℝ)+1
  have hx : 0 < x := by unfold x; positivity
  have hu : D/(x+1) ≤ D/x := div_le_div_of_nonneg_left hD hx (by linarith)
  simp only [cap,Nat.cast_add,Nat.cast_one]
  change 0 ≤ min b (D/x)-min b (D/(x+1)) ∧ x^2*(min b (D/x)-min b (D/(x+1))) ≤ _
  refine ⟨sub_nonneg.mpr (min_le_min le_rfl hu),?_⟩
  have h : min b (D/x)-min b (D/(x+1)) ≤ D/x-D/(x+1) := by
    rcases le_total b (D/(x+1)) with h|h
    · rw [min_eq_left h,min_eq_left (h.trans hu),sub_self]
      exact sub_nonneg.mpr hu
    · rw [min_eq_right h]
      exact sub_le_sub (min_le_right _ _) le_rfl
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
  have hq : 0 < x+1 := by linarith
  field_simp
  linarith

def mass (S : Finset ι) (d : ι → ℕ) (w : ι → ℝ) (n : ℕ) :=
  ∑ i ∈ S, if d i ≤ n then w i else 0

def excess (S : Finset ι) (d : ι → ℕ) (w : ι → ℝ) (b D : ℝ) (n : ℕ) :=
  ∑ i ∈ S, w i * (cap b D (min (d i) n)-cap b D n)

theorem excess_step (S : Finset ι) (d : ι → ℕ) (w : ι → ℝ) (b D : ℝ) (n : ℕ) :
    excess S d w b D (n+1) = excess S d w b D n +
       mass S d w n * (cap b D n - cap b D (n+1)) := by
  rw [excess,excess,mass,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : d i ≤ n
  · rw [if_pos h,min_eq_left h,min_eq_left (Nat.le_succ_of_le h)]
    ring
  · rw [if_neg h,min_eq_right (by omega : n ≤ d i),min_eq_right (by omega : n+1 ≤ d i)]
    ring

theorem excess_bound (hD : 0 ≤ D) (hC : 0 ≤ C)
    (h : ∀ n, mass S d w n ≤ R+C*((n:ℝ)+1)^2) (n : ℕ) :
    excess S d w b D n ≤ R*(cap b D 0-cap b D n)+C*n*D := by
  induction n with
  | zero => simp [excess]
  | succ n ih =>
    rw [excess_step,Nat.cast_add,Nat.cast_one]
    obtain ⟨hp,hu⟩ := cap_drop b hD n
    refine (add_le_add ih (mul_le_mul_of_nonneg_right (h n) hp)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hu hC]

end KAM.II.Abel
