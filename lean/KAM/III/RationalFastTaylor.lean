import KAM.III.SignedSecant
import KAM.III.VariationTaylor

noncomputable section
namespace KAM.III
open Set Finset Polynomial

def fastTaylor (f : ℕ → ℝ → ℝ) (a : ℝ) (k n : ℕ) : ℝ[X] :=
  ∑ i ∈ range (n+1), C (f (k+i) a/(i.factorial:ℝ))*(X-C a)^i

theorem fastTaylor_natDegree (f : ℕ → ℝ → ℝ) (a : ℝ) (k n : ℕ) :
    (fastTaylor f a k n).natDegree ≤ n := by
  unfold fastTaylor
  refine natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,natDegree_pow,natDegree_X_sub_C,zero_add,mul_one]
  exact Nat.le_of_lt_succ (mem_range.mp hj)

theorem fastTaylor_at_center (f : ℕ → ℝ → ℝ) (a : ℝ) (k n : ℕ) :
    (fastTaylor f a k n).eval a=f k a := by
  unfold fastTaylor
  rw [sum_range_succ']
  simp [Polynomial.eval_finsetSum]

theorem fastTaylor_derivative (f : ℕ → ℝ → ℝ) (a : ℝ) (k n : ℕ) :
    (fastTaylor f a k (n+1)).derivative=fastTaylor f a (k+1) n := by
  unfold fastTaylor
  rw [derivative_sum,sum_range_succ']
  simp only [pow_zero,mul_one,derivative_C,add_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [derivative_mul,derivative_C,zero_mul,zero_add,derivative_pow_succ,derivative_X_sub_C,mul_one]
  have H : f (k+(j+1)) a/((j+1).factorial:ℝ)*(j+1:ℝ)=
      f (k+1+j) a/(j.factorial:ℝ) := by
    rw [show k+(j+1)=k+1+j by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    field_simp
  rw [← mul_assoc,← Polynomial.C_mul, H]

theorem fastTaylor_remainder (f : ℕ → ℝ → ℝ) {a b C₀ : ℝ} (hab : a ≤ b) (hC : 0 ≤ C₀)
    (hf : ∀ k ≤ 4, ∀ x ∈ Icc a b, HasDerivAt (f k) (f (k+1) x) x)
    (h₅ : ∀ x ∈ Icc a b, |f 5 x| ≤ C₀)
    (n k : ℕ) (hkn : k+n=4) (x : ℝ) (hx : x ∈ Icc a b) :
    |f k x-(fastTaylor f a k n).eval x| ≤ C₀*(b-a)^(n+1) := by
  induction n generalizing k x with
  | zero =>
    have hk : k=4 := by omega
    subst k
    have H := signed_secant hx.1 (fun y hy => hf 4 le_rfl y ⟨hy.1,hy.2.trans hx.2⟩)
      (fun y hy => abs_le.mp (h₅ y ⟨hy.1,hy.2.trans hx.2⟩))
    have h₁ : |f 4 x-f 4 a| ≤ C₀*(x-a) := abs_le.mpr ⟨by linarith [H.1],H.2⟩
    simpa only [fastTaylor,Nat.zero_add,range_one,sum_singleton,Nat.factorial_zero,Nat.cast_one,div_one,
      Nat.add_zero,pow_zero,mul_one,eval_C,pow_one] using
      h₁.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) hC)
  | succ n ih =>
    let g := fun t => f k t-(fastTaylor f a k (n+1)).eval t
    let dg := fun t => f (k+1) t-(fastTaylor f a (k+1) n).eval t
    have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt g (dg t) t := by
      have H := (hf k (by omega) t ht).sub (polyEval_hasDerivAt (fastTaylor f a k (n+1)) t)
      change HasDerivAt g (f (k+1) t-(fastTaylor f a k (n+1)).derivative.eval t) t at H
      rwa [fastTaylor_derivative] at H
    have hg : g a=0 := by dsimp [g]; rw [fastTaylor_at_center,sub_self]
    have H := signed_secant hx.1 (fun t ht => hd t ⟨ht.1,ht.2.trans hx.2⟩)
      (fun t ht => abs_le.mp (ih (k+1) (by omega) t ⟨ht.1,ht.2.trans hx.2⟩))
    rw [hg,sub_zero] at H
    have h₁ : |g x| ≤ C₀*(b-a)^(n+1)*(x-a) := abs_le.mpr ⟨by linarith [H.1],H.2⟩
    exact h₁.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a)
      (by positivity)).trans_eq (by rw [pow_succ (b-a) (n+1),mul_assoc]))

theorem fastTaylor_C5 (f : ℕ → ℝ → ℝ) {a b C₀ η : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C₀) (_hη : 0 ≤ η)
    (hf : ∀ k ≤ 4, ∀ x ∈ Icc a b, HasDerivAt (f k) (f (k+1) x) x)
    (h₅ : ∀ x ∈ Icc a b, |f 5 x| ≤ C₀) (hs : C₀*(b-a)^5 ≤ η) :
    ∃ T : ℝ[X], T.natDegree ≤ 4 ∧
      (∀ x ∈ Icc a b, |f 0 x-T.eval x| ≤ η) ∧
      (∀ x ∈ Icc a b, |f 1 x-T.derivative.eval x| ≤ C₀*(b-a)^4) ∧
      (b-a)*(C₀*(b-a)^4) ≤ η := by
  refine ⟨fastTaylor f a 0 4,fastTaylor_natDegree _ _ _ _,?_,?_,?_⟩
  · intro x hx
    exact (fastTaylor_remainder f hab hC hf h₅ 4 0 (by norm_num) x hx).trans hs
  · intro x hx
    rw [show (4:ℕ)=3+1 by norm_num,fastTaylor_derivative]
    exact fastTaylor_remainder f hab hC hf h₅ 3 1 (by norm_num) x hx
  · exact (show (b-a)*(C₀*(b-a)^4)=C₀*(b-a)^5 by ring).trans_le hs

end KAM.III
