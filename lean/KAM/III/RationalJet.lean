import KAM.III.RationalShift

noncomputable section
namespace KAM.III

/-- Expressions in the normalized slow derivatives and the normalized derivatives of the
fast change of variables. Each multiplication is differentiated by the product rule. -/
inductive FastExpr where
  | slow (k : ℕ)
  | fast (k : ℕ)
  | add (x y : FastExpr)
  | mul (x y : FastExpr)

namespace FastExpr

def eval (A B : ℕ → ℝ) : FastExpr → ℝ
  | slow k => A k
  | fast k => B k
  | add x y => eval A B x + eval A B y
  | mul x y => eval A B x * eval A B y

def prime : FastExpr → FastExpr
  | slow k => mul (slow (k+1)) (fast 0)
  | fast k => fast (k+1)
  | add x y => add x.prime y.prime
  | mul x y => add (mul x.prime y) (mul x y.prime)

def order : FastExpr → ℕ
  | slow k | fast k => k
  | add x y | mul x y => max x.order y.order

theorem prime_order (e : FastExpr) : e.prime.order ≤ e.order+1 := by
  induction e with
  | slow k => simp [prime,order]
  | fast k => rfl
  | add x y hx hy =>
    simp only [prime,order,max_le_iff]
    exact ⟨hx.trans (Nat.succ_le_succ (le_max_left _ _)),hy.trans (Nat.succ_le_succ (le_max_right _ _))⟩
  | mul x y hx hy =>
    simp only [prime,order,max_le_iff]
    have h₁ : x.order ≤ max x.order y.order := le_max_left _ _
    have h₂ : y.order ≤ max x.order y.order := le_max_right _ _
    omega

theorem eval_hasDerivAt (e : FastExpr) {A B : ℕ → ℝ → ℝ} {x : ℝ}
    (hA : ∀ k ≤ e.order, HasDerivAt (A k) (A (k+1) x*B 0 x) x)
    (hB : ∀ k ≤ e.order, HasDerivAt (B k) (B (k+1) x) x) :
    HasDerivAt (fun y => e.eval (fun k => A k y) (fun k => B k y))
      (e.prime.eval (fun k => A k x) (fun k => B k x)) x := by
  induction e with
  | slow k => exact hA k le_rfl
  | fast k => exact hB k le_rfl
  | add e f he hf =>
    exact (he (fun k hk => hA k (hk.trans (le_max_left _ _)))
      (fun k hk => hB k (hk.trans (le_max_left _ _)))).add
      (hf (fun k hk => hA k (hk.trans (le_max_right _ _)))
        (fun k hk => hB k (hk.trans (le_max_right _ _))))
  | mul e f he hf =>
    exact (he (fun k hk => hA k (hk.trans (le_max_left _ _)))
      (fun k hk => hB k (hk.trans (le_max_left _ _)))).mul
      (hf (fun k hk => hA k (hk.trans (le_max_right _ _)))
        (fun k hk => hB k (hk.trans (le_max_right _ _))))

def size (M : ℝ) : FastExpr → ℝ
  | slow _ | fast _ => M
  | add x y => size M x + size M y
  | mul x y => size M x * size M y

def lip (M : ℝ) : FastExpr → ℝ
  | slow _ | fast _ => 1
  | add x y => lip M x + lip M y
  | mul x y => lip M x * size M y + size M x * lip M y

theorem size_nonneg {M : ℝ} (hM : 0 ≤ M) (e : FastExpr) : 0 ≤ e.size M := by
  induction e with
  | slow _ | fast _ => exact hM
  | add _ _ he hf => exact add_nonneg he hf
  | mul _ _ he hf => exact mul_nonneg he hf

theorem lip_nonneg {M : ℝ} (hM : 0 ≤ M) (e : FastExpr) : 0 ≤ e.lip M := by
  induction e with
  | slow _ | fast _ => exact zero_le_one
  | add _ _ he hf => exact add_nonneg he hf
  | mul e f he hf => exact add_nonneg (mul_nonneg he (f.size_nonneg hM)) (mul_nonneg (e.size_nonneg hM) hf)

theorem eval_bound (e : FastExpr) {A B : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ k ≤ e.order, |A k| ≤ M) (hB : ∀ k ≤ e.order, |B k| ≤ M) :
    |e.eval A B| ≤ e.size M := by
  induction e with
  | slow k => exact hA k le_rfl
  | fast k => exact hB k le_rfl
  | add e f he hf =>
    exact (abs_add_le _ _).trans (add_le_add
      (he (fun k hk => hA k (hk.trans (le_max_left _ _))) (fun k hk => hB k (hk.trans (le_max_left _ _))))
      (hf (fun k hk => hA k (hk.trans (le_max_right _ _))) (fun k hk => hB k (hk.trans (le_max_right _ _)))))
  | mul e f he hf =>
    change |e.eval A B*f.eval A B| ≤ e.size M*f.size M
    rw [abs_mul]
    exact mul_le_mul
      (he (fun k hk => hA k (hk.trans (le_max_left _ _))) (fun k hk => hB k (hk.trans (le_max_left _ _))))
      (hf (fun k hk => hA k (hk.trans (le_max_right _ _))) (fun k hk => hB k (hk.trans (le_max_right _ _))))
      (abs_nonneg _) (e.size_nonneg hM)

end FastExpr
end KAM.III
