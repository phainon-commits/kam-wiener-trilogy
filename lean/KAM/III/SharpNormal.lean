import KAM.III.SharpLambda
import KAM.III.SharpMiddleColumn

/-! The universal profile in the high-budget and dominant-gain ranges. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

def normalCost (A : ℝ) := compose A (2000*spanFactor)+middleCost

theorem normalCost_pos (hA : 0 ≤ A) : 0 < normalCost A :=
  add_pos_of_nonneg_of_pos (compose_nn hA
    (mul_nonneg (by norm_num) (zero_le_one.trans span_ge))) middleCost_pos

theorem normal_invoice (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f)
    (hft : ‖f‖ ≤ t) (hP : h.P j ≤ N+1) (hN : N < L)
    (hm : Middle (h.P j) (h.Q j) L) (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (hδ : widthCost (h.P j) ‖proj N f‖ ≤ 1/16) (hA : 0 ≤ A)
    (hK : (h.Q j:ℝ)^(2-r)*Profile.K ≤
      lambda (h.P j) (h.Q j) N t*(1+A*error (h.P j)))
    (hb : normalCost A*t ≤ 1) (z : ℂ) (hz : ‖z‖ = 1) :
    Invoice (h.P j) (h.Q j) N t ‖proj N f‖ ‖column ω r 0 f (cosine L z hz)‖ (normalCost A) := by
  let m := ‖proj N f‖
  let x := m+clusterNonlinearError (h.P j) N
  let Λ := lambda (h.P j) (h.Q j) N t
  let V := (h.Q j:ℝ)^(2-r)
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  have hl := Nat.zero_lt_of_lt hN
  have h₀ : 0 ≤ m := norm_nonneg _
  have htm := (Wiener.proj_norm N f).trans hft
  have hΛ : 0 < Λ := lambda_pos hp hq N _
  have hV : 0 ≤ V := by unfold V; positivity
  have hx : 0 ≤ x := add_nonneg h₀ (by unfold clusterNonlinearError; positivity)
  have hx' : x ≤ 3 := (add_le_add ((Wiener.proj_norm N f).trans ht)
    (nonlinear_range hp hP).2).trans (by norm_num)
  have hsp := zero_lt_one.trans_le span_ge
  have hK' : 3 ≤ Profile.K :=
    (by norm_num : (3:ℝ) ≤ 6.85).trans (peak_lower.trans ((W_le_C zero_le_one).trans
      (C_le_K zero_lt_one)))
  have hv := middle_column h reg hf ht he hP hN hm hs hδ hK'
    (fun _ => axis_K h reg hf he hl hp _) z hz
  apply visible_invoice hp hq h₀ htm (normalCost_pos hA).le hb
  have hd := middleCost_pos
  apply bill_sum (A:=A) (B:=2000*spanFactor) (D:=middleCost) hV
    (lambda_scale _ _ _ (h₀.trans htm)) hx le_rfl hx' hA (by positivity) hd.le
  apply hv.trans
  apply add_le_add
  · have he : error (h.P j) ≤ x := (nonlinear_range hp hP).1.trans (le_add_of_nonneg_left h₀)
    have hk : V*Profile.K ≤ Λ*(1+A*x) := hK.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hA)) hΛ.le)
    have hh := width_pos hp h₀
    apply mul_le_mul hk _ (by positivity) (by positivity)
    rw [mul_assoc (2000:ℝ) spanFactor]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (width_nonlinear hp hP) (by norm_num))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (nonlinear_range hp hP).1) (by positivity)

end KAM.III.Sharp
