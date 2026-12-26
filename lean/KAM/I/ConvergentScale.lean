import KAM.I.ConvergentBest

/-! The denominator weight and its decay in the first half of an interval. -/
noncomputable section
namespace KAM.I.CF
open KAM.I.Strip

variable {ω A : ℝ}

def Pair.W (u : Pair ω) (A : ℝ) := (u.q:ℝ)^(-A) * (u.Q:ℝ)^2

namespace Pair
variable (u : Pair ω)
theorem W_pos (A : ℝ) : 0 < u.W A := mul_pos (Real.rpow_pos_of_pos u.qpos _) (pow_pos u.Qpos _)

theorem K_le_W (h : u.q < u.Q) (A : ℝ) :
    K ω A u.q ≤ u.W A := by
  have h1 := (u.chord_pair h).1
  have hp : 0 < chord ω u.q := pos_of_mul_pos_right (by linarith : 0 < (u.Q:ℝ)*chord ω u.q)
    u.Qpos.le
  have hd : (chord ω u.q)⁻¹ ≤ u.Q := (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)
  rw [K, W, div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) (by positivity)

theorem W_le_K (h : u.q < u.Q) (A : ℝ) :
    u.W A ≤ (2*Real.pi)^2 * K ω A u.q := by
  obtain ⟨h₁,h₂⟩ := u.chord_pair h
  have hp : 0 < chord ω u.q := pos_of_mul_pos_right (by linarith : 0 < (u.Q:ℝ)*chord ω u.q)
    u.Qpos.le
  rw [K,W,← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc,← mul_pow,mul_comm ((2*Real.pi)^2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2) (by positivity)

theorem first_half_gain (h : u.q < u.Q) {k : ℕ} (hk : 1 ≤ k) (hsmall : 2*k < u.Q) :
    (chord ω k)⁻¹ ≤ (u.Q:ℝ)*u.q/k := by
  have he := u.err_eq h
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hks : 2*(k:ℝ) < u.Q := by exact_mod_cast hsmall
  have hp := lt_of_lt_of_le u.xp (he.ge.trans (u.err_best h hk (by omega)))
  have hc := chord_lower ω k
  have hdp : 0 < chord ω k := by linarith
  rw [inv_le_iff_one_le_mul₀ hdp,div_mul_eq_mul_div,one_le_div hk0]
  have ht := mul_le_mul_of_nonneg_left hc (mul_pos u.Qpos u.qpos).le
  have h₀ : (k:ℝ)*u.x < 1/2 := by
    nlinarith only [mul_lt_mul_of_pos_right hks u.xp,u.x_upper]
  have hl : 1 ≤ 2*u.Q*u.x := by
    nlinarith only [u.x_lower, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u.hQ) u.xp.le]
  have hh := determinant ω k u.q
  rw [Int.cast_natCast, Int.cast_natCast, abs_of_pos hk0, abs_of_pos u.qpos, he] at hh
  rcases hh with hq|hq
  · nlinarith only [mul_le_mul_of_nonneg_left hl hk0.le, mul_pos u.Qpos (mul_pos u.qpos hp),
      congrArg (fun z => (u.Q:ℝ)*z) hq,ht]
  · have hb : (1:ℝ)/2 ≤ u.q * err ω k := by linarith
    nlinarith only [hks,mul_le_mul_of_nonneg_left hb u.Qpos.le,ht,u.Qpos]

theorem first_half (h : u.q < u.Q) {k : ℕ} (hk : u.q ≤ k)
    (hsmall : 2*k < u.Q) (A : ℝ) :
    K ω A k ≤ u.W A * ((u.q:ℝ)/k)^(A+2) := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast u.hq.trans hk
  have hh := u.first_half_gain h (u.hq.trans hk) hsmall
  rw [K,div_eq_mul_inv,← inv_pow]
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr (show 0 ≤ chord ω k from norm_nonneg _)) hh 2)
    (show 0 ≤ (k:ℝ)^(-A) by positivity)).trans_eq
  rw [W, Real.rpow_add (div_pos u.qpos hk0),Real.rpow_two,
    Real.div_rpow u.qpos.le hk0.le, Real.rpow_neg u.qpos.le, Real.rpow_neg hk0.le]
  have hq := u.qpos
  field_simp

theorem last_half {k : ℕ} (hk : 1 ≤ k) (hkQ : k < u.Q)
    (hbig : u.Q ≤ 2*k) (hA : 0 ≤ A) (hω : Irrational ω) :
    K ω A k ≤ 2^A * (u.step hω).W A := by
  let v := u.step hω
  have hv : v.q < v.Q := u.step_strict hω
  have hc : chord ω u.Q ≤ chord ω k :=
    v.chord_best hv hk (hkQ.trans (u.step_strict hω))
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hr : 0 < chord ω u.Q := chord_pos hω (by exact_mod_cast (show 0 < u.Q from u.hq.trans u.hQ).ne')
  apply le_trans _ (mul_le_mul_of_nonneg_left (v.K_le_W hv A) (by positivity : 0 ≤ (2:ℝ)^A))
  change K ω A k ≤ 2^A * K ω A u.Q
  have ht : (u.Q:ℝ)^A ≤ 2^A * (k:ℝ)^A := by
    rw [← Real.mul_rpow (by norm_num) hk0.le]
    exact Real.rpow_le_rpow u.Qpos.le (by exact_mod_cast hbig) hA
  rw [K_ratio,K_ratio,← mul_div_assoc,div_le_div_iff₀ (by positivity)
    (Real.rpow_pos_of_pos u.Qpos _)]
  have hh := pow_le_pow_left₀ (inv_nonneg.mpr (hr.le.trans hc)) (inv_anti₀ hr hc) 2
  exact (mul_le_mul hh ht (Real.rpow_nonneg u.Qpos.le _) (sq_nonneg _)).trans_eq (by ring)

end Pair
end KAM.I.CF
