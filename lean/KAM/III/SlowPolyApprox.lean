import KAM.III.SlowPolyCut

/-! Approximation of an analytic Wiener series by the same real polynomial on all slow cells. -/
noncomputable section
namespace KAM.III.Slow
open KAM.I KAM.I.Strip KAM.II
open Wiener (X proj)

variable {ω p x V S t C : ℝ} {hw : Irrational ω} {f : X} {j K L : ℕ}

open Finset Filter
variable {ρ R : ℝ} {n : ℕ} {u : Strip.Seq}


theorem coarse_error (hR : 1 ≤ R) (hr : 0 ≤ ρ)
    (hh : R ≤ Real.exp (ρ*(R/(12*Real.exp 1)))) (hu : Mem ρ u) (hx : |x| ≤ 3) :
    |(eval u x).re-(coarse R u).eval x| ≤ 2/R * size ρ u := by
  let F (k : ℤ) := if k ∈ modes R then (approxMode (u k) k ⌊R⌋₊).eval x else 0
  have hF : HasSum F ((coarse R u).eval x) := by
    have he : HasSum F (∑ k ∈ modes R, F k) :=
      hasSum_sum_of_ne_finset_zero (fun k hk => if_neg hk)
    rw [coarse,Polynomial.eval_finsetSum]
    exact (Finset.sum_congr rfl (fun k hk => show F k = _ from if_pos hk)) ▸ he
  have hs : HasSum (fun k => (u k*wave k x).re) (eval u x).re :=
    Complex.hasSum_re ((hu.terms (by simpa using hr : |(x:ℂ).im| ≤ ρ)).of_norm.hasSum)
  rw [← Real.norm_eq_abs]
  apply (hs.sub hF).norm_le_of_bounded (hu.summable.hasSum.mul_left (2/R))
  intro k
  simp only [Real.norm_eq_abs,F]
  split
  next hk =>
    refine (upper_mode hR hx hk (u k)).trans ?_
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) (weight_ge_one hr k))
      (div_nonneg (by norm_num) (zero_le_one.trans hR))
  next hk =>
    rw [sub_zero]
    exact lower_mode hR hr hh hk _ _

def polySize (p : ℝ) := p^(0.120:ℝ)

theorem coarse_late :
    ∀ᶠ p : ℝ in atTop, ∀ K : ℕ, 0 < K → (K:ℝ) ≤ cutoff p →
      polySize p ≤ Real.exp (width K*(polySize p/(12*Real.exp 1))) := by
  let b : ℝ := 1/512/(12*Real.exp 1)
  have hb : 0 < b := by unfold b; positivity
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 12000 b hb).comp
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00001))
  filter_upwards [eventually_gt_atTop (0:ℝ),he.eventually (gt_mem_nhds zero_lt_one)] with p hp h
  intro K hK hS
  change (p^(0.00001:ℝ))^(12000:ℝ) * Real.exp (-b*p^(0.00001:ℝ)) < 1 at h
  rw [← Real.rpow_mul hp.le,show (0.00001:ℝ)*12000=0.120 by norm_num,
    neg_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)] at h
  refine h.le.trans (Real.exp_le_exp.mpr ?_)
  have h₁ : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  have h₂ : 0 < cutoff p := Real.rpow_pos_of_pos hp _
  have h₃ : b*p^(0.00001:ℝ) = (1/512/cutoff p)*(polySize p/(12*Real.exp 1)) := by
    rw [polySize,show (0.120:ℝ)=0.11999+0.00001 by norm_num,Real.rpow_add hp]
    change b*_ = _ * (cutoff p * _ / _)
    unfold b
    field_simp
  rw [h₃]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) h₁ hS)
    (by unfold polySize; positivity)

end KAM.III.Slow
