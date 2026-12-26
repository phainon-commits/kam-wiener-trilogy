import KAM.III.SharpCombine

/-! The sharp low-carrier bound below Q over eight, before paying with the observed mass. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def error (P : ℕ) := (P:ℝ)^(-c₀)

theorem error_pos (hp : 0 < P) : 0 < error P :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp) _

theorem error_le (hp : 0 < P) : error P ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hp) (by norm_num [c₀])

theorem save (hp : 0 < P) {a : ℝ} (ha : a ≤ -c₀) :
    (P:ℝ)^a ≤ error P :=
  Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp) ha

theorem low_column (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f)
    (hP : h.P j ≤ N+1) (hN : N < L) (hQ : 8*L < h.Q j)
    (hbig : 2 ≤ (h.P j:ℝ)) (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (ha : 0 ≤ A) (hb : price (h.P j) ‖proj N f‖ ≤ 1/40)
    (hc : (L:ℝ) ≤ lStar (h.P j) →
      projectedMass (h.P j) L (carrier (L:ℤ) (axis ω r 0 f)) ≤
        1+A*(1+(L:ℝ)/kStar (h.P j))*(h.P j:ℝ)^(-c₀)) (z : ℂ) (hz : ‖z‖ = 1) :
    4*Real.pi^2*‖column ω r 0 f (cosine L z hz)‖ ≤
      h.secondProfile j ((N:ℝ)+1)*(1+lowCost A*(‖proj N f‖+error (h.P j))) := by
  let x := ‖proj N f‖+error (h.P j)
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have h₀ := error_pos hp
  have h₁ := error_le hp
  have hx : 0 ≤ x := add_nonneg (norm_nonneg _) h₀.le
  have hx' : x ≤ 2 := by unfold x; linarith [(Wiener.proj_norm N f).trans ht]
  have het : error (h.P j) ≤ x := le_add_of_nonneg_left (norm_nonneg _)
  have hm := (exact_packet h reg hf ht he (Nat.zero_lt_of_lt hN) (by omega : L ≤ h.Q j)).2
  obtain ⟨hg,hu,hv⟩ := weighted_mass h j hN hQ ha hm hc
  have hG : 0 ≤ gain r (h.P j) (h.Q j) L := by unfold gain; positivity
  have hZ := hG.trans hg
  have hS := proj_nn (h.P j) L (carrier (L:ℤ) (axis ω r 0 f))
  have hk := massCost_nn ha
  have hu' := hu.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left het hk)) hZ)
  have hv' := hv.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left het spillCost_pos.le) hZ)
  have hpw : widthCost (h.P j) ‖proj N f‖ ≤ spanFactor*x :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (save hp (by norm_num [c₀]))) (zero_le_one.trans span_ge)
  have hpp : price (h.P j) ‖proj N f‖ ≤ pay*x :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (save hp (by norm_num [c₀]))) pay_pos.le
  have hd := (sharp_diagonal h reg hf ht he hP hN hQ hbig hs).trans
    (diag_price hG hS hk hx hx' hg hu'
      ((save hp (by norm_num [c₀] : (-0.01:ℝ) ≤ -c₀)).trans het)
      (by positivity : 0 ≤ (h.P j:ℝ)^(-0.504:ℝ))
      ((save hp (by norm_num [c₀])).trans het) (width_pos hp (norm_nonneg _)).le hpw)
  have hr := response_price hG hS hk hx hx' hg hu' hv' hpp
  apply (mul_le_mul_of_nonneg_left (sharp_transfer h reg hf ht he hP hN hQ hb z hz)
    (show 0 ≤ 4*Real.pi^2 by positivity)).trans
  rw [mul_add]
  exact (add_le_add hd hr).trans_eq (by unfold lowCost x; ring)

end KAM.III.Sharp
