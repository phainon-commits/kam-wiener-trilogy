import KAM.III.SharpPayment
import KAM.III.ProfileLinearUpper
import KAM.III.ProfileTransitionLarge

/-! Combining the two terms of the target maximum without a factor two. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

def lambda (P Q N : ℕ) (t : ℝ) :=
  clusterLambda P Q N (Profile.C (clusterBudget P Q t))

def Invoice (P Q N : ℕ) (t m v A : ℝ) : Prop :=
  4*Real.pi^2*(t-m)*v ≤ t*lambda P Q N t*(1+A*clusterNonlinearError P N)

theorem lambda_pos (hp : 0 < P) (hq : 0 < Q) (N : ℕ) (t : ℝ) :
    0 < lambda P Q N t :=
  clusterLambda_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq) _ _

theorem budget_pos (hp : 0 < P) (hq : 0 < Q) (ht : 0 < t) : 0 < clusterBudget P Q t := by
  unfold clusterBudget
  positivity

theorem lambda_peak (P Q N : ℕ) (ht : 0 ≤ t) : clusterLambda P Q N Profile.W ≤ lambda P Q N t := by
  have hT : 0 ≤ clusterBudget P Q t := by unfold clusterBudget; positivity
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_right (W_le_C hT) (by positivity))

theorem lambda_scale (P Q N : ℕ) (ht : 0 ≤ t) :
    (Q:ℝ)^(2-r) ≤ lambda P Q N t :=
  (le_mul_of_one_le_left (by positivity) (by linarith [peak_lower] : 1 ≤ Profile.W)).trans
    ((le_max_right _ _).trans (lambda_peak P Q N ht))

theorem lambda_low (h : SparsePairs hw) (j N : ℕ) (ht : 0 ≤ t) :
    h.secondProfile j ((N:ℝ)+1) ≤ lambda (h.P j) (h.Q j) N t :=
  max_le (lambda_scale _ _ _ ht) (le_max_left _ _)

theorem Invoice.mono {m v b : ℝ} (hp : 0 < P) (hq : 0 < Q) (ht : 0 ≤ t)
    (hi : Invoice P Q N t m v A) (hb : A ≤ b) : Invoice P Q N t m v b := by
  have hl := lambda_pos hp hq N t
  have he : 0 ≤ clusterNonlinearError P N := by unfold clusterNonlinearError; positivity
  unfold Invoice at hi ⊢
  exact hi.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb he)) (by positivity))

theorem visible_invoice {m v : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (hm : 0 ≤ m) (hmt : m ≤ t) (ha : 0 ≤ A) (ht : A*t ≤ 1)
    (hv : 4*Real.pi^2*v ≤ lambda P Q N t*(1+A*(m+clusterNonlinearError P N))) :
    Invoice P Q N t m v A :=
  pay_visible hm hmt (by unfold clusterNonlinearError; positivity) ha
    (lambda_pos hp hq N t).le ht hv

theorem width_error (hp : 0 < P) {m : ℝ} :
    widthCost P m ≤ spanFactor*(m+error P) :=
  mul_le_mul_of_nonneg_left (add_le_add le_rfl (save hp (by norm_num [c₀])))
    (zero_le_one.trans span_ge)

theorem width_nonlinear (hp : 0 < P) (hk : P ≤ N+1) {m : ℝ} :
    widthCost P m ≤ spanFactor*(m+clusterNonlinearError P N) :=
  (width_error hp).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (nonlinear_range hp hk).1)
    (zero_le_one.trans span_ge))

end KAM.III.Sharp
