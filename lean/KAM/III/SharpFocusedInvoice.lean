import KAM.III.SharpFocused

/-! The focused column in the finite-budget regime, including the empty path. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

theorem focused_invoice (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f)
    (ht₀ : 0 < t) (hft : ‖f‖ ≤ t) (htp : t ≤ 8*(h.P j:ℝ)^(-0.1499:ℝ))
    (hP : h.P j ≤ N+1) (hN : N < L) (hm : Middle (h.P j) (h.Q j) L)
    (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (hδ : widthCost (h.P j) ‖proj N f‖ ≤ 1/16) (ha : 0 ≤ A)
    (hg : Focus (h.Q j) L (widthCost (h.P j) ‖proj N f‖) →
      Adjusted (h.P j) (h.Q j) (carrier (L:ℤ) (axis ω r 0 f)) t ‖proj N f‖ A)
    (z : ℂ) (hz : ‖z‖ = 1) :
    Invoice (h.P j) (h.Q j) N t ‖proj N f‖ ‖column ω r 0 f (cosine L z hz)‖ (focusedCost A) := by
  let P := h.P j
  let Q := h.Q j
  let m := ‖proj N f‖
  let Λ := lambda P Q N t
  let δ := widthCost P m
  let V := (Q:ℝ)^(2-r)
  let e := error P
  have hp : 0 < P := SparsePairs.den_pos hw _
  have hq : 0 < Q := SparsePairs.den_pos hw _
  have hΛ : 0 < Λ := lambda_pos hp hq N _
  have hV : 0 ≤ V := by unfold V; positivity
  have h₀ : 0 ≤ m := norm_nonneg _
  have hm₀ : m ≤ t := (Wiener.proj_norm N f).trans hft
  have he₀ : 0 < e := error_pos hp
  have he₁ : e ≤ 1 := error_le hp
  have he₂ : e ≤ clusterNonlinearError P N := (nonlinear_range hp hP).1
  have hsp := zero_lt_one.trans_le span_ge
  have hC := focusedCost_pos ha
  unfold Invoice
  change 4*Real.pi^2*(t-m)*_ ≤ t*Λ*(1+focusedCost A*clusterNonlinearError P N)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left he₂ hC.le)) (by positivity : 0 ≤ t*Λ))
  rcases hm₀.eq_or_lt with hm'|hm'
  · rw [hm',sub_self,mul_zero,zero_mul]
    positivity
  have hv := middle_column h reg hf ht he hP hN hm hs hδ
    (penaltyBudget_lower hp hq ht₀ h₀ hm' ha) (fun hF => penaltyBudget_sum ht₀ hm' (hg hF)) z hz
  have hd : 0 < δ := width_pos hp h₀
  have hm₁ : m+e ≤ 9*e := by
    have hh : m ≤ 8*e := (hm'.le.trans htp).trans
      (mul_le_mul_of_nonneg_left (save hp (by norm_num [c₀])) (by norm_num))
    linarith
  have hδ' : 2000*δ ≤ 18000*spanFactor*e := by
    have h := (width_error hp).trans (mul_le_mul_of_nonneg_left hm₁ hsp.le)
    change δ ≤ _ at h
    linarith only [h]
  have h₁ := mul_le_mul (penaltyBudget_le hp hq ht₀ hm' ha N)
    (add_le_add (le_refl 1) hδ') (by positivity) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (compose_le ha
    (by positivity : 0 ≤ 18000*spanFactor) he₀.le (by linarith)) (by positivity : 0 ≤ t*Λ)
  have hM := middleCost_pos
  have h₃ := mul_le_mul (mul_le_mul (sub_le_self t h₀) (mul_le_mul_of_nonneg_left
    (lambda_scale P Q N ht₀.le) hM.le) (mul_nonneg hM.le hV) ht₀.le) hm₁
    (add_nonneg h₀ he₀.le) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hm'.le)
  unfold focusedCost
  dsimp only [Λ,V,δ,e,m,P,Q] at *
  linarith only [h₁,h₂,h₃,h₄]

end KAM.III.Sharp
