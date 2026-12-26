import KAM.I.FitBidisk
import KAM.I.JetIdentify

/-! The coefficients on a line y=ηx from a two-variable power series. -/
open Filter Topology Metric
noncomputable section
namespace KAM.I.Fit
open Grid

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def diagonal (a : ℕ → ℕ → Y) (η : ℝ) (j : ℕ) :=
  ∑ i ∈ Finset.range (j+1), η^(j-i) • a i (j-i)

theorem diagonal_step (a : ℕ → ℕ → Y) (η : ℝ) (j : ℕ) :
    diagonal a η (j+1) = η^(j+1) • a 0 (j+1) + diagonal (fun i => a (i+1)) η j := by
  rw [diagonal,Finset.sum_range_succ',add_comm]
  simp [diagonal]

theorem diagonal_zero (a : ℕ → ℕ → Y) (j : ℕ) : diagonal a 0 j = a j 0 := by
  rw [diagonal,Finset.sum_eq_single_of_mem j (by simp)]
  · simp
  · intro i hi hne
    have h : j-i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    simp [zero_pow h]

@[fun_prop] theorem diagonal_continuous (a : ℕ → ℕ → Y) (j : ℕ) :
    Continuous (fun η => diagonal a η j) := by
  unfold diagonal
  fun_prop

theorem triangular (a : ℕ → ℕ → Y) (η x : ℝ) (n : ℕ) :
    row n (diagonal a η) x =
      ∑ i ∈ Finset.range n, x^i • row (n-i) (a i) (η*x) := by
  induction n generalizing a with
  | zero => simp [row]
  | succ n ih =>
    have he (j : ℕ) : diagonal a η (j+1) =
        η^(j+1) • a 0 (j+1) + diagonal (fun i => a (i+1)) η j := diagonal_step _ _ _
    rw [Finset.sum_range_succ',add_comm (G := Y)]
    simp only [Nat.sub_zero,Nat.succ_sub_succ_eq_sub,pow_zero,one_smul,pow_succ',mul_smul,
      ← Finset.smul_sum,← ih (fun i => a (i+1))]
    rw [row_step,row_step (a := a 0)]
    have h0 : diagonal a η 0 = a 0 0 := by simp [diagonal]
    rw [h0,mul_smul,← smul_comm x η,add_assoc,← smul_add]
    congr 2
    simp only [row,he,smul_add,Finset.sum_add_distrib,Finset.smul_sum,mul_pow]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by rw [smul_smul,smul_smul,pow_succ]; ring_nf)

theorem triangular_bound {a : ℕ → ℕ → Y} {f : ℕ → Y} {z : Y} {x η B : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1/2) (hp : 0 < η) (hp' : η ≤ 1)
    (hb : ∀ i j, ‖a i j‖ ≤ B)
    (hi : ∀ i, Tendsto (fun n => row n (a i) (η*x)) atTop (𝓝 (f i)))
    (ho : Tendsto (fun n => row n f x) atTop (𝓝 z)) (n : ℕ) :
    ‖z - row n (diagonal a η) x‖ ≤ (4*B+n*(2*B))*x^n := by
  have hy : |η*x| ≤ x := by
    rw [abs_of_pos (by positivity)]
    exact mul_le_of_le_one_left hx.le hp'
  have hy' := hy.trans hx'
  have hb' := (norm_nonneg _).trans (hb 0 0)
  have hf (i : ℕ) : ‖f i‖ ≤ 2*B := le_of_tendsto' (hi i).norm (row_norm hy' (hb i))
  have h1 : ‖z-row n f x‖ ≤ x^n*(2*(2*B)) := by
    have h := row_remainder (t := 1) (show |x| ≤ 1/2 by rwa [abs_of_pos hx])
      hf (by simpa using ho : Tendsto (fun j => (1:ℝ) • row j f x) atTop (𝓝 z)) n
    simpa [abs_of_pos hx] using h
  have h2 (i : ℕ) (hi' : i ∈ Finset.range n) :
      ‖x^i • f i - x^i • row (n-i) (a i) (η*x)‖ ≤ x^n*(2*B) := by
    have h := row_remainder (t := 1) hy' (hb i) (by simpa using hi i :
      Tendsto (fun j => (1:ℝ) • row j (a i) (η*x)) atTop (𝓝 (f i))) (n-i)
    simp only [one_smul,abs_one,one_mul] at h
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ x^i)).trans
    rw [← mul_assoc]
    have ih := Finset.mem_range.mp hi'
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy _)
      (by positivity)).trans_eq (by rw [← pow_add,Nat.add_sub_of_le ih.le])
  apply (norm_sub_le_norm_sub_add_norm_sub _ (row n f x) _).trans
  rw [triangular,row,← Finset.sum_sub_distrib]
  apply (add_le_add h1 ((norm_sum_le _ _).trans (Finset.sum_le_sum h2))).trans
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

end KAM.I.Fit
