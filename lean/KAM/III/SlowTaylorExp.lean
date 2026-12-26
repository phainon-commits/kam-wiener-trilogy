import KAM.III.SlowTailPrice
import KAM.III.FlowJetData

/-! Polynomial approximation of a single Fourier mode by real parts of its Taylor coefficients. -/
noncomputable section
namespace KAM.III.Slow
open KAM.I KAM.I.Strip KAM.II
open Wiener (X proj)

variable {ω p x V S t C : ℝ} {hw : Irrational ω} {f : X} {j K L : ℕ}

open Finset Filter
variable {ρ R : ℝ} {n : ℕ} {u : Strip.Seq}


theorem exp_remainder (z : ℂ) (hz : 2*Real.exp 1*‖z‖ ≤ n) :
    ‖Complex.exp z - ∑ m ∈ range n, z^m / (m.factorial:ℂ)‖ ≤ 2/((n:ℝ)+1) := by
  have h₁ : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  have h₂ : ‖z‖ / (n.succ:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [norm_nonneg z]
  have h₃ : (n:ℝ) + 1 ≤ 2^n := by
    exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  have h₄ : 2^n*(‖z‖^n/(n.factorial:ℝ)) ≤ 1 := by
    have he := Real.pow_div_factorial_le_exp (n:ℝ) (by positivity) n
    rw [show Real.exp (n:ℝ) = (Real.exp 1)^n by simp [← Real.exp_nat_mul]] at he
    apply (mul_le_mul_iff_right₀ (show 0 < (Real.exp 1)^n by positivity)).mp
    rw [← mul_div_assoc,← mul_div_assoc,← mul_pow,← mul_pow,mul_one,show Real.exp 1*(2*‖z‖) = 2*Real.exp 1*‖z‖ by ring]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz n)
      (by positivity)).trans he
  refine (Complex.exp_bound' h₂).trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [(mul_le_mul_of_nonneg_right h₃ (show 0 ≤ ‖z‖^n/(n.factorial:ℝ)
    by positivity)).trans h₄]

def approxMode (a : ℂ) (k : ℤ) (n : ℕ) : Polynomial ℝ :=
  ∑ m ∈ range n, Polynomial.C (a*(mode k^m/(m.factorial:ℂ))).re * Polynomial.X^m

theorem approx_degree (a : ℂ) (k : ℤ) (n : ℕ) : (approxMode a k n).natDegree ≤ n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (mem_range.mp hm).le

theorem approx_eval (a : ℂ) (k : ℤ) (n : ℕ) (x : ℝ) :
    (approxMode a k n).eval x =
      (a * ∑ m ∈ range n, (mode k * (x:ℂ))^m/(m.factorial:ℂ)).re := by
  rw [approxMode,Polynomial.eval_finsetSum,Finset.mul_sum,Complex.re_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    mul_pow,mul_div_right_comm,← mul_assoc a,← Complex.ofReal_pow,Complex.mul_re _ ((x^m:ℝ):ℂ),
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

end KAM.III.Slow
