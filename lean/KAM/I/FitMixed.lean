import KAM.I.FitDiagonal

/-! Reading off the diagonal coefficients of an analytic bidisk. -/
open Filter Topology Metric
namespace KAM.I.Fit
open Grid
open Wiener (L1)

theorem Bidisk.diagonal_bound {g : ℂ → ℂ → L1} {S : Set ℂ} {B : ℝ}
    (h : Bidisk g S B) {x η : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2)
    (hp : 0 < η) (hp' : η ≤ 1) (n : ℕ) :
    ‖(η*x)⁻¹ • g (↑(η*x)) x - row n (diagonal (pairCoeff g) η) x‖ ≤
      (4*B+n*(2*B))*x^n := by
  have hy := mul_pos hp hx
  have hy' := (mul_le_of_le_one_left hx.le hp').trans hx'
  have hz : (↑(η*x) : ℂ) ∈ S := h.cover (by
    simp only [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
    linarith)
  have h0 (i : ℕ) : diskCoeff (g 0) i = 0 := by
    exact norm_le_zero_iff.mp (disk_bound (f := g 0) (B := 0) (by simp [h.zero]) i)
  have he (i : ℕ) : Tendsto (fun n => row n (pairCoeff g i) (η*x)) atTop
      (𝓝 ((η*x)⁻¹ • diskCoeff (g (↑(η*x))) i)) :=
    disk_shift (h.hol_x i) (h0 i) hy (by linarith)
  apply triangular_bound hx hx' hp hp' h.coeff_bound he _ n
  have hl := (disk_row (h.inner _ hz) (x := x) (by rw [abs_of_pos hx];linarith)).const_smul (η*x)⁻¹
  apply hl.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [row,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    change (η*x)⁻¹ • x^i • (diskCoeff (g (↑(η*x))) i) = x^i • (η*x)⁻¹ • (diskCoeff (g (↑(η*x))) i)
    rw [smul_smul,smul_smul,mul_comm])

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem row_match {a b : ℕ → Y} {f : ℝ → Y} {B D : ℝ} (n : ℕ)
    (ha : ∀ x : ℝ, 0 < x → x ≤ 1/2 → ‖f x-row (n+1) a x‖ ≤ B*x^(n+1))
    (hb : ∀ x : ℝ, 0 < x → x ≤ 1/2 → ‖f x-row (n+1) b x‖ ≤ D*x^(n+1)) :
    a n = b n := by
  have h (ε : ℝ) (hε : 0 < ε) :
      ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, 0 < x → x ≤ r →
        ‖row (n+1) (fun j => a j-b j) x‖ ≤ ε*x^n := by
    let L := max 1 (B+D)
    have hl : 0 < L := lt_of_lt_of_le one_pos (le_max_left _ _)
    refine ⟨min (1/2) (ε/L),by positivity,?_⟩
    intro x hx h'
    obtain ⟨h1,h2⟩ := le_min_iff.mp h'
    rw [← row_sub]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (f x) _).trans
    rw [norm_sub_rev _ (f x)]
    apply (add_le_add (ha x hx h1) (hb x hx h1)).trans
    rw [← add_mul,pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_max_right 1 (B+D)) hx.le).trans
        ((le_div_iff₀' hl).mp h2)) (by positivity)
  exact sub_eq_zero.mp (Jet.row_unique n h n le_rfl)

end KAM.I.Fit
