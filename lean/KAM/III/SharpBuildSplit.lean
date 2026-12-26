import KAM.III.SharpPhaseSplit

/-! Uniform construction throughout the small-budget transition. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile
variable {h : SparsePairs hw}

theorem Stages.split (a : Stages h j) (reg : Shell.Regime ω 2 1 C r)
    (hk : (h.P j:ℝ)^(1.1:ℝ) ≤ (N:ℝ)+1) (hn : N < L)
    (ht : 0 < t) (hT : clusterBudget (h.P j) (h.Q j) t ≤ (h.P j:ℝ)^(0.0001:ℝ))
    (ht' : t ≤ 8*(h.P j:ℝ)^(-0.1499:ℝ)) (hft : ‖f‖ ≤ t)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (he : proj L f = f)
    (hδ : widthCost (h.P j) ‖proj N f‖ ≤ 1/16)
    (hh : Focus (h.Q j) L (widthCost (h.P j) ‖proj N f‖)) :
    ∃ (p : Phase) (R : ℝ → ℝ), Split (h.P j) (h.Q j) L t ‖proj N f‖
      (axis ω r 0 f) (initial ω (h.P j) f) p R := by
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  have hp₁ : 1 < h.P j := by exact_mod_cast (show 1 < (h.P j:ℝ) by linarith [a.big])
  have hJ := observed hp₁ hk
  have hl := Nat.zero_lt_of_lt hn
  have h₀ := initial_mem h reg hf (h.P j)
  have hu := (finite_prefix reg hw h.data.out hl hf he).1
  have hc₀ := lift_cont (by positivity) h₀
  have hc := lift_cont (by positivity) hu.mem
  obtain ⟨hx,hy⟩ := a.middle_tests reg hf hft hJ ht'
  let p := profile (h.P j) L (middle ω (h.P j) f) (middle_real _ _ _)
  let R (x : ℝ) := 2*Real.pi*(L:ℝ)*(Shell.realLift (axis ω r 0 f) x-
    Shell.realLift (initial ω (h.P j) f) x)-p.val ((h.P j:ℝ)*x)
  refine ⟨p,R,relative_profile hp hq ht (norm_nonneg _)
    ((Wiener.proj_norm _ _).trans hft) ht' hh (middle_real _ _ _) hx,?_,?_,?_⟩
  · exact (continuous_const.mul (hc.sub hc₀)).sub
      (p.continuous.comp (continuous_const.mul continuous_id'))
  · exact split_estimate h reg hf he hp hy (a.late_eval reg hf hft (hJ.trans hn.le))
      ht hT (hh.crude hδ)
  · intro x
    unfold R
    ring

end KAM.III.Sharp
