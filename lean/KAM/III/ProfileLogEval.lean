import KAM.III.ProfileLarge
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Evaluating the Wiener logarithm and deriving the large-budget rate. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip

theorem logSeq_eval {u : Seq} (hu : Mem 0 u) (h : size 0 u ≤ 0.8) (x : ℝ) :
    eval (logSeq u) x = Complex.log (1+eval u x) := by
  let z := eval u x
  have hz : ‖z‖ < 1 :=
    ((hu.eval_bound (z:=x) (by simp)).trans h).trans_lt (by norm_num)
  rw [logSeq,eval_series (logTerm_mem hu) (logTerm_summable hu (by norm_num) (by norm_num) h)
    (by simp)]
  simp_rw [logTerm,eval_scale,eval_positivePower hu]
  change (∑' n : ℕ, logScale n*z^(n+1)) = Complex.log (1+z)
  have ht := Complex.hasSum_taylorSeries_log hz
  rw [← ht.tsum_eq,← ht.summable.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one,CharP.cast_eq_zero,div_zero,zero_add]
  apply tsum_congr
  intro n
  unfold logScale
  push_cast
  ring

theorem exp_logSeq {u : Seq} (hu : Mem 0 u) (h : size 0 u ≤ 0.8) (x : ℝ) :
    Complex.exp (eval (logSeq u) x) = 1+eval u x := by
  rw [logSeq_eval hu h x]
  apply Complex.exp_log
  have hb := (hu.eval_bound (z:=x) (by simp)).trans h
  intro he
  have hu' : eval u x = -1 := by linear_combination he
  rw [hu',norm_neg,norm_one] at hb
  norm_num at hb

theorem profile_large_budget :
    ∃ M ≥ 0, ∀ T ≥ 1, 0 ≤ K-C T ∧ K-C T ≤ M*asymptoticRate T :=
  large_budget_of_exp_series (fun _ => exp_logSeq)

end KAM.III.Profile

