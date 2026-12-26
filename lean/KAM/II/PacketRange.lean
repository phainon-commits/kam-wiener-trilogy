import KAM.II.WindowGain

/-! Parameters of the progression estimate. The zero row of the
curvature maximum is zero. -/
noncomputable section
namespace KAM.II.Window
open KAM.I KAM.I.Strip
variable {ω τ γ r s A : ℝ} {N L : ℕ}

structure InRange (w : Window ω N) (A : ℝ) (L : ℕ) : Prop where
  high : N < L
  lo : w.P ≤ L
  hi : 8*L < w.Q
  tail : rho ω A N*(L:ℝ)^A < (w.Q:ℝ)^2

def curvature (w : Window ω N) (r : ℝ) :=
  ⨆ i : Fin (w.P+1), (i.val:ℝ)^2 * K ω r i.val

variable (w : Window ω N)

theorem curvature_le {B : ℝ} (h : ∀ j : ℕ, j ≤ w.P → (j:ℝ)^2 * K ω r j ≤ B) :
    w.curvature r ≤ B := by
  exact ciSup_le fun i => h i.val (Nat.le_of_lt_succ i.isLt)

theorem le_curvature (r : ℝ) {j : ℕ} (hj : j ≤ w.P) :
    (j:ℝ)^2 * K ω r j ≤ w.curvature r := by
  unfold curvature
  exact le_ciSup (Set.finite_range (fun i : Fin (w.P+1) =>
    (i.val:ℝ)^2*K ω r i.val)).bddAbove ⟨j,Nat.lt_succ_of_le hj⟩

theorem curvature_pos (hw : Irrational ω) (r : ℝ) : 0 < w.curvature r :=
  (mul_pos (by norm_num : 0 < (↑(1:ℕ):ℝ)^2) (K_pos hw r one_pos)).trans_le
    (w.le_curvature r w.u.hq)

theorem curvature_upper (h : Assumptions ω τ γ r s) :
    w.curvature r ≤ (γ⁻¹)^2*(w.P:ℝ) := by
  apply w.curvature_le
  intro j hj
  rcases Nat.eq_zero_or_pos j with h₀|hp
  · subst j
    simp only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
    positivity
  have hx : 1 ≤ (j:ℝ) := by exact_mod_cast hp
  have hy := zero_lt_one.trans_le hx
  have hh : (j:ℝ)^2 * K ω r j = K ω (2*τ) j * (j:ℝ)^(2+2*τ-r) := by
    rw [K,K,← Real.rpow_two,← mul_div_assoc,div_mul_eq_mul_div,
      ← Real.rpow_add hy,← Real.rpow_add hy]
    ring_nf
  rw [hh]
  refine mul_le_mul (h.divisor.K_bound h.pos j) ?_ (by positivity) (sq_nonneg _)
  exact (Real.rpow_le_self_of_one_le hx (by linarith [h.regular])).trans (Nat.cast_le.mpr hj)

end KAM.II.Window
