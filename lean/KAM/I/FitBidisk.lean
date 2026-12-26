import KAM.I.FitShift

/-! Extract x first, y second. For the quotient the retained coefficients
are (i,j+1) of the difference, with the y radius already divided out. -/
open Filter Topology Metric
noncomputable section
namespace KAM.I.Fit
open Wiener (L1 X)
open Grid

def pairCoeff (g : ℂ → ℂ → L1) (i j : ℕ) :=
  diskCoeff (fun z => diskCoeff (g z) i) (j+1)

structure Bidisk (g : ℂ → ℂ → L1) (S : Set ℂ) (B : ℝ) : Prop where
  op : IsOpen S
  cover : closedBall (0 : ℂ) 1 ⊆ S
  inner : ∀ z ∈ S, DiffContOnCl ℂ (g z) (ball 0 1)
  bound : ∀ z ∈ S, ∀ w : ℂ, ‖w‖ = 1 → ‖g z w‖ ≤ B
  outer : ∀ x : ℝ, 0 < x → x < 1/2 → DifferentiableOn ℂ (fun z => g z x) S
  zero : ∀ z : ℂ, g 0 z = 0
  real : ∀ y : ℝ, 0 < y → y < 1/2 → ∀ x : ℝ, 0 < x → x < 1/2 → g y x ∈ X

variable {g : ℂ → ℂ → L1} {S : Set ℂ} {B : ℝ} (h : Bidisk g S B)
include h

theorem Bidisk.bound_x (i : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : ‖diskCoeff (g z) i‖ ≤ B :=
  disk_bound (h.bound z (h.cover (by simp [mem_closedBall,hz]))) i

theorem Bidisk.hol_x (i : ℕ) : DiffContOnCl ℂ (fun z => diskCoeff (g z) i) (ball 0 1) :=
  disk_of_open h.cover (diskCoeff_hol h.op h.inner h.bound h.outer i)

theorem Bidisk.in_real (i j : ℕ) : pairCoeff g i j ∈ X := by
  apply disk_real (h.hol_x i) (h.bound_x i) _ (j+1)
  intro y hy hy'
  have hz : (y:ℂ) ∈ S := h.cover (by
    simp only [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
    linarith)
  exact disk_real (h.inner _ hz) (h.bound _ hz) (h.real y hy hy') i

theorem Bidisk.coeff_bound (i j : ℕ) : ‖pairCoeff g i j‖ ≤ B :=
  disk_bound (h.bound_x i) (j+1)

theorem Bidisk.expansion (m : ℕ) {x y : ℝ}
    (hx : |x| ≤ 1/2) (hy : 0 < y) (hy' : y ≤ 1/2) :
    Tendsto (fun n => rect (m+(n+1)) (n+1) (pairCoeff g) x y) atTop (𝓝 (y⁻¹ • g y x)) := by
  have hz : (y : ℂ) ∈ S := h.cover (by
    simp only [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
    linarith)
  have h0 (i : ℕ) : diskCoeff (g 0) i = 0 := by
    exact norm_le_zero_iff.mp (disk_bound (f := g 0) (B := 0) (by simp [h.zero]) i)
  have he (i : ℕ) : Tendsto (fun n => row n (pairCoeff g i) y) atTop
      (𝓝 (y⁻¹ • diskCoeff (g y) i)) :=
    disk_shift (h.hol_x i) (h0 i) hy (by linarith)
  apply rectangular hx (by rwa [abs_of_pos hy]) h.coeff_bound he _ m
  have hl := (disk_row (h.inner _ hz) (x := x) (by linarith)).const_smul y⁻¹
  apply hl.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [row,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    change y⁻¹ • x^i • (diskCoeff (g y) i) = x^i • y⁻¹ • (diskCoeff (g y) i)
    rw [smul_smul,smul_smul,mul_comm])

end KAM.I.Fit
