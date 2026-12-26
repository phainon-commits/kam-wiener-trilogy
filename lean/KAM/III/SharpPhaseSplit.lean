import KAM.III.SharpBudgetScale
import KAM.III.SharpStartMoment

/-! The real phase decomposition and its observation-dependent cost. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile
variable {h : SparsePairs hw}

def initial (ω : ℝ) (P : ℕ) (f : X) := axis ω r 0 (proj (start P) f)

theorem initial_mem (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (P : ℕ) :
    Mem ((1/32:ℝ)/((start P+1:ℕ):ℝ)) (initial ω P f) :=
  (finite_prefix reg hw h.data.out (Nat.succ_pos _)
    ((Wiener.proj_norm (start P) f).trans hf) (proj_embed (Nat.le_succ _) _)).1.mem

structure Split (P Q L : ℕ) (t m : ℝ) (u v : Strip.Seq) (p : Phase) (R : ℝ → ℝ) : Prop where
  cost : 2*Real.pi*p.cost/clusterBudget P Q t ≤ (1+relCost*error P)*(m/t)
  cont : Continuous R
  rem : ∀ x, |R x| ≤ remainderCost*error P
  eq : ∀ x, 2*Real.pi*(L:ℝ)*(Shell.realLift u x-Shell.realLift v x) = p.val ((P:ℝ)*x)+R x

theorem lift_cont (hρ : 0 < ρ) (hm : Mem ρ u) : Continuous (Shell.realLift u) :=
  continuous_iff_continuousAt.mpr fun x => (lift_deriv hρ hm x).continuousAt

theorem split_estimate (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (he : proj L f = f) (hp : 0 < P)
    (h₁ : Bound (away P) (middle ω P f) (awayLoss*unitScale P Q*decay P*t))
    (h₂ : ∀ x : ℝ, |(eval (Slow.band ω r 0 f (stop P) L) x).re| ≤
      lateLoss*unitScale P Q*decay P*t)
    (ht : 0 < t) (hT : clusterBudget P Q t ≤ (P:ℝ)^(0.0001:ℝ)) (hl : (L:ℝ) ≤ 2*Q)
    (x : ℝ) :
    |2*Real.pi*(L:ℝ)*(Shell.realLift (axis ω r 0 f) x-Shell.realLift (initial ω P f) x) -
      (profile P L (middle ω P f) (middle_real _ _ _)).val ((P:ℝ)*x)| ≤
      remainderCost*error P := by
  let p := profile P L (middle ω P f) (middle_real _ _ _)
  let a := (eval (Slow.band ω r 0 f (stop P) L) x).re
  let b := (eval (middle ω P f) x).re
  let c := 2*Real.pi*(L:ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  have ha : |c*a| ≤ c*(lateLoss*unitScale P Q*decay P*t) := by
    rw [abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (h₂ x) hc
  have hb : |c*b-p.val ((P:ℝ)*x)| ≤ c*(awayLoss*unitScale P Q*decay P*t) :=
    profile_error hp L (middle_real _ _ _) h₁ x
  rw [initial,real_split (H:=stop P) h reg hf he x]
  change |c*(a+b)-p.val ((P:ℝ)*x)| ≤ _
  rw [mul_add,add_sub_assoc]
  apply (abs_add_le _ _).trans ((add_le_add ha hb).trans _)
  refine le_trans (le_of_eq ?_) (relative_remainder hp ht hT hl)
  unfold c
  ring

end KAM.III.Sharp
