import KAM.III.RationalJet

noncomputable section
namespace KAM.III.FastExpr

theorem eval_difference (e : FastExpr) {A₀ A₁ B₀ B₁ : ℕ → ℝ} {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hA₀ : ∀ k ≤ e.order, |A₀ k| ≤ M) (hA₁ : ∀ k ≤ e.order, |A₁ k| ≤ M)
    (hB₀ : ∀ k ≤ e.order, |B₀ k| ≤ M) (hB₁ : ∀ k ≤ e.order, |B₁ k| ≤ M)
    (hA : ∀ k ≤ e.order, |A₁ k-A₀ k| ≤ ε) (hB : ∀ k ≤ e.order, |B₁ k-B₀ k| ≤ ε) :
    |e.eval A₁ B₁-e.eval A₀ B₀| ≤ ε*e.lip M := by
  induction e with
  | slow k => simpa only [eval,lip,mul_one] using hA k le_rfl
  | fast k => simpa only [eval,lip,mul_one] using hB k le_rfl
  | add e f he hf =>
    have h₁ (k : ℕ) (hk : k ≤ e.order) : k ≤ (add e f).order := hk.trans (le_max_left _ _)
    have h₂ (k : ℕ) (hk : k ≤ f.order) : k ≤ (add e f).order := hk.trans (le_max_right _ _)
    have ha := he (fun k hk => hA₀ k (h₁ k hk)) (fun k hk => hA₁ k (h₁ k hk))
      (fun k hk => hB₀ k (h₁ k hk)) (fun k hk => hB₁ k (h₁ k hk))
      (fun k hk => hA k (h₁ k hk)) (fun k hk => hB k (h₁ k hk))
    have hb := hf (fun k hk => hA₀ k (h₂ k hk)) (fun k hk => hA₁ k (h₂ k hk))
      (fun k hk => hB₀ k (h₂ k hk)) (fun k hk => hB₁ k (h₂ k hk))
      (fun k hk => hA k (h₂ k hk)) (fun k hk => hB k (h₂ k hk))
    change |e.eval A₁ B₁+f.eval A₁ B₁-(e.eval A₀ B₀+f.eval A₀ B₀)| ≤ ε*(e.lip M+f.lip M)
    rw [add_sub_add_comm,mul_add]
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  | mul e f he hf =>
    have h₁ (k : ℕ) (hk : k ≤ e.order) : k ≤ (mul e f).order := hk.trans (le_max_left _ _)
    have h₂ (k : ℕ) (hk : k ≤ f.order) : k ≤ (mul e f).order := hk.trans (le_max_right _ _)
    have ha := he (fun k hk => hA₀ k (h₁ k hk)) (fun k hk => hA₁ k (h₁ k hk))
      (fun k hk => hB₀ k (h₁ k hk)) (fun k hk => hB₁ k (h₁ k hk))
      (fun k hk => hA k (h₁ k hk)) (fun k hk => hB k (h₁ k hk))
    have hb := hf (fun k hk => hA₀ k (h₂ k hk)) (fun k hk => hA₁ k (h₂ k hk))
      (fun k hk => hB₀ k (h₂ k hk)) (fun k hk => hB₁ k (h₂ k hk))
      (fun k hk => hA k (h₂ k hk)) (fun k hk => hB k (h₂ k hk))
    have hsa := e.eval_bound hM (fun k hk => hA₀ k (h₁ k hk)) (fun k hk => hB₀ k (h₁ k hk))
    have hsb := f.eval_bound hM (fun k hk => hA₁ k (h₂ k hk)) (fun k hk => hB₁ k (h₂ k hk))
    change |e.eval A₁ B₁*f.eval A₁ B₁-e.eval A₀ B₀*f.eval A₀ B₀| ≤
      ε*(e.lip M*f.size M+e.size M*f.lip M)
    rw [show e.eval A₁ B₁*f.eval A₁ B₁-e.eval A₀ B₀*f.eval A₀ B₀ =
      (e.eval A₁ B₁-e.eval A₀ B₀)*f.eval A₁ B₁ +
        e.eval A₀ B₀*(f.eval A₁ B₁-f.eval A₀ B₀) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul ha hsb (abs_nonneg _) (mul_nonneg hε (e.lip_nonneg hM)))
      (mul_le_mul hsa hb (abs_nonneg _) (e.size_nonneg hM))).trans_eq ?_
    ring

def derivativeProduct : ℕ → FastExpr
  | 0 => mul (slow 0) (fast 0)
  | n+1 => (derivativeProduct n).prime

theorem derivativeProduct_order (n : ℕ) : (derivativeProduct n).order ≤ n := by
  induction n with
  | zero => decide
  | succ n ih => exact (prime_order (derivativeProduct n)).trans (Nat.succ_le_succ ih)

end KAM.III.FastExpr
