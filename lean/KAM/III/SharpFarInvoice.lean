import KAM.III.SharpLambda
import KAM.III.SharpHighColumn
import KAM.III.SharpSingleBand

/-! Final payment for carriers beyond Q times the small growing threshold. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

def extremeCost := compose 8192 (64*spanFactor) + (farCost*spanFactor+omitCost)

theorem extremeCost_pos : 0 < extremeCost := by
  have hh := zero_lt_one.trans_le span_ge
  have := farCost_pos
  have := omitCost_pos
  unfold extremeCost compose
  positivity

theorem far_invoice (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f)
    (hft : ‖f‖ ≤ t) (hP : h.P j ≤ N+1) (hN : N < L) (hk : N+1 ≤ h.Q j)
    (hQ : h.Q j ≤ 8*L) (hl : (h.Q j:ℝ)*(h.P j:ℝ)^(0.01:ℝ) ≤ L)
    (hδ : widthCost (h.P j) ‖proj N f‖ ≤ 1/16)
    (hr : ∀ i : ℕ, N < i → 4*Real.pi^2*Strip.K ω r i ≤ clusterLambda (h.P j) (h.Q j) N Profile.W*
      (1+8192*clusterLinearError (h.P j) N))
    (hb : extremeCost*t ≤ 1) (z : ℂ) (hz : ‖z‖ = 1) :
    Invoice (h.P j) (h.Q j) N t ‖proj N f‖ ‖column ω r 0 f (cosine L z hz)‖ extremeCost := by
  let m := ‖proj N f‖
  let x := m+clusterNonlinearError (h.P j) N
  let Λ := lambda (h.P j) (h.Q j) N t
  let V := (h.Q j:ℝ)^(2-r)
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  have hL := Nat.zero_lt_of_lt hN
  have h₀ : 0 ≤ m := norm_nonneg _
  have hm := (Wiener.proj_norm N f).trans hft
  have ht₀ := h₀.trans hm
  have hΛ : 0 < Λ := lambda_pos hp hq N _
  have hV : 0 ≤ V := by unfold V; positivity
  have hx : 0 ≤ x := add_nonneg h₀ (by unfold clusterNonlinearError; positivity)
  have hx' : x ≤ 3 := by
    exact (add_le_add ((Wiener.proj_norm N f).trans ht) (nonlinear_range hp hP).2).trans (by norm_num)
  have hsp := zero_lt_one.trans_le span_ge
  have hd := width_pos hp h₀
  have hs := high_extreme hp h₀ hl
  have hu := (finite_prefix reg hw h.data.out hL hf he).1
  have hi : ∀ i : ℕ, N < i → 4*Real.pi^2*Strip.K ω r i ≤ Λ*(1+8192*x) := by
    intro i hi
    apply (hr i hi).trans
    refine mul_le_mul (lambda_peak _ _ _ ht₀) ?_ (by unfold clusterLinearError; positivity) hΛ.le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((linear_error_le hp N).trans (le_add_of_nonneg_left h₀)) (by norm_num))
  have hh := single_band h j hL hd hδ hs hk (by positivity) hi
    (carrier_row hu.mem (Jet.unpack_real _ _).2 (by positivity) L)
  have hv := high_column h reg hf ht he hP hN hQ hh z hz
  apply visible_invoice hp hq h₀ hm extremeCost_pos.le hb
  have hD := farCost_pos
  have hM := omitCost_pos
  apply bill_sum (A:=8192) (B:=64*spanFactor) (D:=farCost*spanFactor+omitCost)
    hV (lambda_scale _ _ _ ht₀) hx le_rfl hx' (by norm_num) (by positivity) (by positivity)
  have hδ' : widthCost (h.P j) m ≤ spanFactor*x := width_nonlinear hp hP
  have hv₁ := mul_le_mul_of_nonneg_left hδ'
    (by positivity : 0 ≤ Λ*(1+8192*x)*64)
  have hv₂ := mul_le_mul_of_nonneg_left hδ' (by positivity : 0 ≤ farCost*V)
  have hv₃ := mul_le_mul_of_nonneg_left (add_le_add (le_refl m) (nonlinear_range hp hP).1)
    (by positivity : 0 ≤ omitCost*V)
  change _ ≤ Λ*(1+8192*x)*(1+64*widthCost (h.P j) m)+
    farCost*V*widthCost (h.P j) m+omitCost*V*(m+error (h.P j)) at hv
  change _ ≤ Λ*(1+8192*x)*(1+64*spanFactor*x)+(farCost*spanFactor+omitCost)*V*x
  dsimp only [x] at *
  linarith only [hv,hv₁,hv₂,hv₃]

end KAM.III.Sharp
