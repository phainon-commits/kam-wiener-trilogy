import KAM.I.FitMixed

/-! Diagonal identification uses normalized differences, with a separate
real amplitude parameter η. -/
open Filter Topology Metric
namespace KAM.I.Fit
open Grid
open Wiener (L1)

theorem row_linear (a b : ℕ → L1) (t x : ℝ) (n : ℕ) :
    row n (fun i => t • (a i-b i)) x = t • (row n a x - row n b x) := by
  rw [row,row_sub, row, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul,smul_smul,mul_comm]

theorem shift_bound {F : ℂ → L1} {M x : ℝ} (hd : DiffContOnCl ℂ F (ball 0 1))
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖F z‖ ≤ M) (hz : F 0 = 0)
    (hx : 0 < x) (hx' : x ≤ 1/2) (n : ℕ) :
    ‖x⁻¹ • F x - row n (fun i => diskCoeff F (i+1)) x‖ ≤ x^n*(2*M) := by
  have hs : Tendsto (fun j => (1:ℝ) • row j (fun i => diskCoeff F (i+1)) x)
      atTop (𝓝 (x⁻¹ • F x)) := by
    simp only [one_smul]
    exact disk_shift hd hz hx (by linarith)
  have h := row_remainder (show |x| ≤ 1/2 by rwa [abs_of_pos hx])
    (fun i => disk_bound hb (i+1)) hs n
  simpa [abs_of_pos hx] using h

theorem Bidisk.line {g : ℂ → ℂ → L1} {S : Set ℂ} {B M η v : ℝ}
    (h : Bidisk g S B) (hp : 0 < η) (hp' : η ≤ 1)
    {F G : ℂ → L1} (hd : DiffContOnCl ℂ F (ball 0 1))
    (hd' : DiffContOnCl ℂ G (ball 0 1))
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖F z‖ ≤ M) (hb' : ∀ z : ℂ, ‖z‖ = 1 → ‖G z‖ ≤ M)
    (hz : F 0 = 0) (hz' : G 0 = 0)
    (he : ∀ x : ℝ, 0 < x → x ≤ 1/2 → g (↑(η*x)) x = v • (F x - G x))
    (m : ℕ) :
    diagonal (pairCoeff g) η m = (η⁻¹*v) • (diskCoeff F (m+1) - diskCoeff G (m+1)) := by
  let a := fun i => diskCoeff F (i+1)
  let b := fun i => diskCoeff G (i+1)
  apply row_match (a := diagonal (pairCoeff g) η) (b := fun i => (η⁻¹*v) • (a i-b i))
    m (fun x hx hx' => h.diagonal_bound hx hx' hp hp' (m+1))
    (D := |η⁻¹*v| *(4*M))
  intro x hx hx'
  have h1 := shift_bound hd hb hz hx hx' (m+1)
  have h2 := shift_bound hd' hb' hz' hx hx' (m+1)
  have hh : (η*x)⁻¹ • v • (F x - G x) = (η⁻¹*v) • (x⁻¹ • F x - x⁻¹ • G x) := by
    rw [← smul_sub,smul_smul,smul_smul,mul_inv_rev]
    congr 1
    ring
  rw [row_linear,he x hx hx',hh,← smul_sub,norm_smul,Real.norm_eq_abs,
    sub_sub_sub_comm]
  apply (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2))
    (abs_nonneg _)).trans
  exact le_of_eq (by ring)

end KAM.I.Fit
