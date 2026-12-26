import KAM.III.VariationPieces
import KAM.I.NewtonData
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Ordinary polynomials obtained by expanding Fourier exponentials at a
real centre. The strip norm controls the whole Taylor remainder. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip
open Finset Polynomial

def taylorRow (f : Strip.Seq) (n : ℕ) : Strip.Seq :=
  Coeff.diagonal (fun k => mode k ^ n / (n.factorial:ℂ)) f

def taylorTerm (f : Strip.Seq) (x : ℝ) (n : ℕ) : Strip.Seq :=
  ((x:ℂ)^n) • taylorRow f n

private theorem taylor_multiplier {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) (n : ℕ) (k : ℤ) :
    ‖(x:ℂ)^n*(mode k^n/(n.factorial:ℂ))‖ ≤ (|x|/ρ)^n*weight ρ k := by
  have h := Real.pow_div_factorial_le_exp (ρ*‖mode k‖)
    (show 0 ≤ ρ*‖mode k‖ by positivity) n
  rw [norm_mul,norm_pow,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,norm_natCast]
  have he : (|x|/ρ)^n*((ρ*‖mode k‖)^n/(n.factorial:ℝ)) =
      |x|^n*(‖mode k‖^n/(n.factorial:ℝ)) := by
    rw [← mul_div_assoc,← mul_pow,← mul_assoc,div_mul_cancel₀ _ hρ.ne',mul_pow,mul_div_assoc]
  rw [← he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [weight,norm_mode,mul_comm,mul_left_comm,mul_assoc] using h

theorem taylorTerm_size {ρ : ℝ} {f : Strip.Seq} (hf : Mem ρ f)
    (hρ : 0 < ρ) (x : ℝ) (n : ℕ) :
    Mem 0 (taylorTerm f x n) ∧ size 0 (taylorTerm f x n) ≤ (|x|/ρ)^n*size ρ f := by
  have h := hf.multiplier (taylor_multiplier hρ x n)
  rw [sub_self] at h
  have he : taylorTerm f x n =
      Coeff.diagonal (fun k => (x:ℂ)^n*(mode k^n/(n.factorial:ℂ))) f := by
    funext k
    simp [taylorTerm,taylorRow,Coeff.diagonal_apply,mul_assoc]
  exact he.symm ▸ h

private theorem taylorTerm_series {ρ : ℝ} {f : Strip.Seq} (hf : Mem ρ f)
    (hρ : 0 < ρ) {x : ℝ} (hx : |x| ≤ ρ/2) :
    Summable (fun n => size 0 (taylorTerm f x n)) ∧
    series (taylorTerm f x) = translate x f := by
  have hhalf : |x|/ρ ≤ 1/2 := (div_le_iff₀ hρ).2 (by linarith)
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hs : Summable (fun n => size 0 (taylorTerm f x n)) := by
    apply Summable.of_nonneg_of_le (fun _ => size_nonneg _ _) _ (hg.mul_right (size ρ f))
    intro n
    exact (taylorTerm_size hf hρ x n).2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hhalf _) (size_nonneg _ _))
  refine ⟨hs,?_⟩
  funext k
  unfold series taylorTerm taylorRow translate
  simp only [Pi.smul_apply,Coeff.diagonal_apply,smul_eq_mul]
  have he (n : ℕ) : (x:ℂ)^n*(mode k^n/(n.factorial:ℂ)*f k) =
      (mode k*(x:ℂ))^n/(n.factorial:ℂ)*f k := by rw [mul_pow]; ring
  simp_rw [he,tsum_mul_right]
  rw [(NormedSpace.expSeries_div_hasSum_exp (mode k*(x:ℂ))).tsum_eq, ← Complex.exp_eq_exp_ℂ]
  rfl

theorem strip_taylor_bound {ρ : ℝ} {f : Strip.Seq} (hf : Mem ρ f) (hρ : 0 < ρ)
    {x : ℝ} (hx : |x| ≤ ρ/2) (n : ℕ) :
    ‖Strip.eval f x - ∑ m ∈ range n, (x:ℂ)^m * Strip.eval (taylorRow f m) 0‖ ≤
      2*(1/2:ℝ)^n*size ρ f := by
  obtain ⟨hs,he⟩ := taylorTerm_series hf hρ hx
  let a := fun m => Strip.eval (taylorTerm f x m) 0
  have ha j : ‖a j‖ ≤ (1/2:ℝ)^j * size ρ f := by
    have hb := taylorTerm_size hf hρ x j
    have hhalf : |x|/ρ ≤ 1/2 := (div_le_iff₀ hρ).2 (by linarith)
    exact ((hb.1.eval_bound (by simp)).trans hb.2).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hhalf _) (size_nonneg _ _))
  have hr := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hN := Summable.of_nonneg_of_le (fun j => norm_nonneg (a j)) ha (hr.mul_right (size ρ f))
  have hsum : Strip.eval f x = ∑' m, a m := by
    have ht := eval_series (fun m => (taylorTerm_size hf hρ x m).1) hs
      (z := (0:ℂ)) (by simp)
    rw [he,eval_translate,zero_add] at ht
    exact ht
  have hsum' (m : ℕ) : a m = (x:ℂ)^m * Strip.eval (taylorRow f m) 0 := by
    exact eval_scale _ _ _
  have htail : Strip.eval f x - ∑ m ∈ range n, a m = ∑' m, a (m+n) := by
    rw [hsum, sub_eq_iff_eq_add,add_comm]
    exact (hN.of_norm.sum_add_tsum_nat_add n).symm
  simp_rw [← hsum']
  rw [htail]
  have ht : Summable (fun m => ‖a (m+n)‖) :=
    (summable_nat_add_iff n).2 hN
  have hb (m : ℕ) : ‖a (m+n)‖ ≤ (1/2:ℝ)^m*((1/2:ℝ)^n*size ρ f) := by
    convert ha (m+n) using 1
    rw [pow_add,mul_assoc]
  refine (norm_tsum_le_tsum_norm ht).trans
    ((ht.tsum_le_tsum hb (hr.mul_right _)).trans_eq ?_)
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num
  ring


def localTaylor (f : Strip.Seq) (x₀ : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ range n, C (Strip.eval (taylorRow (translate x₀ f) j) 0).re * (X-C x₀)^j

theorem localTaylor_degree (f : Strip.Seq) (x₀ : ℝ) (n : ℕ) :
    (localTaylor f x₀ (n+1)).natDegree ≤ n := by
  unfold localTaylor
  refine natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_C,natDegree_pow,natDegree_X_sub_C,zero_add,mul_one]
  exact Nat.le_of_lt_succ (mem_range.mp hj)

private theorem taylorRow_deriv (f : Strip.Seq) (n : ℕ) :
    taylorRow (D f) n = (n+1:ℂ) • taylorRow f (n+1) := by
  funext k
  simp only [taylorRow,Coeff.diagonal_apply,Pi.smul_apply,smul_eq_mul]
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

theorem localTaylor_derivative (f : Strip.Seq) (x₀ : ℝ) (n : ℕ) :
    (localTaylor f x₀ (n+1)).derivative = localTaylor (D f) x₀ n := by
  unfold localTaylor
  rw [derivative_sum,Finset.sum_range_succ']
  simp only [pow_zero,mul_one,derivative_C,add_zero]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← D_translate,taylorRow_deriv,eval_scale,derivative_mul,derivative_C,zero_mul,zero_add,
    derivative_pow_succ,derivative_X_sub_C,mul_one]
  have he (a : ℂ) : ((j+1:ℂ)*a).re = (j+1:ℝ)*a.re := by
    simp [add_mul,Complex.add_re,Complex.mul_re]
  rw [he,Polynomial.C_mul]
  ring

theorem localTaylor_error {ρ : ℝ} {f : Strip.Seq} (hf : Mem ρ f)
    (hρ : 0 < ρ) {x x₀ : ℝ} (hx : |x-x₀| ≤ ρ/2) (n : ℕ) :
    |(Strip.eval f x).re-(localTaylor f x₀ n).eval x| ≤ 2*(1/2:ℝ)^n*size ρ f := by
  obtain ⟨ht,ht'⟩ := hf.translate_bound x₀
  have h := strip_taylor_bound ht hρ hx n
  rw [ht',eval_translate,← Complex.ofReal_add,sub_add_cancel] at h
  have he : (localTaylor f x₀ n).eval x =
      (∑ j ∈ range n, ((x-x₀:ℝ):ℂ)^j * Strip.eval (taylorRow (translate x₀ f) j) 0).re := by
    unfold localTaylor
    simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]
  rw [he,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans h

/-- The same local polynomial gives simultaneous value and first derivative
accuracy on a quarter of the available strip. -/
theorem localTaylor_C1 {ρ : ℝ} {f : Strip.Seq} (hf : Mem ρ f)
    (hρ : 0 < ρ) {x x₀ : ℝ} (hx : |x-x₀| ≤ ρ/4) (n : ℕ) :
    |(Strip.eval f x).re-(localTaylor f x₀ (n+1)).eval x| ≤ (1/2:ℝ)^n*size ρ f ∧
    |(Strip.eval (D f) x).re-(localTaylor f x₀ (n+1)).derivative.eval x| ≤
      (4/ρ)*(1/2:ℝ)^n*size ρ f := by
  have h := localTaylor_error hf hρ (hx.trans (by linarith)) (n+1)
  have hd := hf.derivative (half_pos hρ)
  rw [show ρ-ρ/2=ρ/2 by ring] at hd
  have ht := localTaylor_error hd.1 (half_pos hρ) (by convert hx using 1; ring) n
  rw [← localTaylor_derivative] at ht
  refine ⟨h.trans_eq (by rw [pow_succ]; ring),ht.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hd.2 (by positivity)).trans_eq ?_
  rw [inv_div]
  ring

end KAM.III


