import KAM.III.SlowTaylorExp

/-! One real polynomial on the entire enlarged fundamental interval. -/
noncomputable section
namespace KAM.III.Slow
open KAM.I KAM.I.Strip KAM.II
open Wiener (X proj)

variable {ω p x V S t C : ℝ} {hw : Irrational ω} {f : X} {j K L : ℕ}

open Finset Filter
variable {ρ R : ℝ} {n : ℕ} {u : Strip.Seq}


def modes (R : ℝ) : Finset ℤ :=
  (Finset.Icc (-(⌊R⌋₊:ℤ)) (⌊R⌋₊:ℤ)).filter (fun k => 12*Real.exp 1*‖mode k‖ ≤ R)

def coarse (R : ℝ) (u : Strip.Seq) : Polynomial ℝ :=
  ∑ k ∈ modes R, approxMode (u k) k ⌊R⌋₊

theorem coarse_degree (R : ℝ) (u : Strip.Seq) :
    (coarse R u).natDegree ≤ ⌊R⌋₊ :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ _ => approx_degree .. 

theorem small_mode {k : ℤ} (h : 12*Real.exp 1*‖mode k‖ ≤ R) : k ∈ modes R := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  have hh : |(k:ℝ)| ≤ R := by
    refine le_trans ?_ h
    rw [norm_mode]
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi] : 1 ≤ 2*Real.pi)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  have hN : k.natAbs ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hh)
  exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),h⟩

theorem upper_mode (hR : 1 ≤ R) (hx : |x| ≤ 3) {k : ℤ} (hk : k ∈ modes R) (a : ℂ) :
    |(a*wave k x).re-(approxMode a k ⌊R⌋₊).eval x| ≤ 2/R*‖a‖ := by
  have hh := (mem_filter.mp hk).2
  have hl : (1:ℝ) ≤ ⌊R⌋₊ := Nat.one_le_cast.mpr (Nat.le_floor (by simpa using hR))
  have hn := Nat.lt_floor_add_one R
  have hz : 2*Real.exp 1*‖mode k*(x:ℂ)‖ ≤ ⌊R⌋₊ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have he := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*Real.exp 1*‖mode k‖ by positivity)
    linarith
  rw [approx_eval,← Complex.sub_re,← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ((exp_remainder _ hz).trans
    (div_le_div_of_nonneg_left (by norm_num) (zero_lt_one.trans_le hR) hn.le)) (norm_nonneg _)

theorem lower_mode (hR : 1 ≤ R) (hr : 0 ≤ ρ) (hh : R ≤ Real.exp (ρ*(R/(12*Real.exp 1))))
    {k : ℤ} (hk : k ∉ modes R) (a : ℂ) (x : ℝ) :
    |(a*wave k x).re| ≤ 2/R*(weight ρ k * ‖a‖) := by
  have hl : R/(12*Real.exp 1) ≤ ‖mode k‖ := (div_le_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact (not_le.mp (mt small_mode hk)).le)
  have he : R ≤ weight ρ k := by
    refine hh.trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mode] at hl
    exact (mul_le_mul_of_nonneg_left hl hr).trans_eq (by ring)
  have hw : ‖wave k x‖ ≤ 1 := by
    simpa [weight] using wave_norm (show |(x:ℂ).im| ≤ 0 by simp) k
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,mul_comm,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (hw.trans ?_) (norm_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (zero_lt_one.trans_le hR)]
  linarith

end KAM.III.Slow
