import KAM.Supplement.BroadDiag
import KAM.Supplement.BroadWindow
import KAM.III.SharpLow

/-! Low-column estimate. The price of changing the exponent affects only the remainder. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def responseCostR (η K : ℝ) :=
  4*Real.pi^2*transPriceR η*(pay+pay*(1+2*K)+spillCost)

theorem responseCostR_pos (η : ℝ) {K : ℝ} (hk : 0 ≤ K) : 0 < responseCostR η K := by
  have ht := transPriceR_pos η
  have hp := pay_pos
  have hs := spillCost_pos
  unfold responseCostR
  positivity

theorem response_priceR (η : ℝ) {G Z S R x a K : ℝ}
    (hg : 0 ≤ G) (hs : 0 ≤ S) (hk : 0 ≤ K) (hx : 0 ≤ x) (hx' : x ≤ 2)
    (hg' : G ≤ Z) (hs' : G*S ≤ Z*(1+K*x)) (hr : G*R ≤ Z*(spillCost*x))
    (ha : a ≤ pay*x) :
    4*Real.pi^2*(transPriceR η*(a+a*S+R)*G) ≤ Z*(responseCostR η K*x) := by
  have hz := hg.trans hg'
  have hp := pay_pos
  have ht := transPriceR_pos η
  have h₁ := mul_le_mul ha hg' hg (mul_nonneg hp.le hx)
  have h₂ := mul_le_mul ha (hs'.trans (mul_le_mul_of_nonneg_left (show 1+K*x ≤ 1+2*K by
    linarith only [mul_le_mul_of_nonneg_left hx' hk]) hz)) (mul_nonneg hg hs)
    (mul_nonneg hp.le hx)
  have hv := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) hr)
    (show 0 ≤ 4*Real.pi^2*transPriceR η by positivity)
  unfold responseCostR
  linarith only [hv]

def lowCostR (η A : ℝ) := diagCost (massCost A) + responseCostR η (massCost A)

theorem lowCostR_pos (η : ℝ) (ha : 0 ≤ A) : 0 < lowCostR η A :=
  add_pos_of_nonneg_of_pos (diagCost_nn (massCost_nn ha)) (responseCostR_pos η (massCost_nn ha))

theorem low_columnR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : exposure h f ≤ 1) (he : proj L f = f)
    (hP : h.P j ≤ N+1) (hN : N < L) (hQ : 8*L < h.Q j)
    (hbig : 2 ≤ (h.P j:ℝ)) (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (ha : 0 ≤ A) (hb : price (h.P j) (exposure h f) ≤ 1/40)
    (hc : (L:ℝ) ≤ lStar (h.P j) →
      projectedMass (h.P j) L (carrier (L:ℤ) (axis ω r 0 f)) ≤
        1+A*(1+(L:ℝ)/kStar (h.P j))*(h.P j:ℝ)^(-c₀)) (z : ℂ) (hz : ‖z‖ = 1) :
    4*Real.pi^2*‖column ω r 0 f (cosine L z hz)‖ ≤
      h.secondProfile j ((N:ℝ)+1)*(1+lowCostR h.γ A*((exposure h f)+error (h.P j))) := by
  let x := (exposure h f)+error (h.P j)
  have hp : 0 < h.P j := ReadyPairs.den_pos hw _
  have h₀ := error_pos hp
  have h₁ := error_le hp
  have hx : 0 ≤ x := add_nonneg (exposure_nn h f) h₀.le
  have hx' : x ≤ 2 := by unfold x; linarith
  have het : error (h.P j) ≤ x := le_add_of_nonneg_left (exposure_nn h f)
  have hm := (exact_packetR h reg hf ht he (Nat.zero_lt_of_lt hN) (by omega : L ≤ h.Q j)).2
  obtain ⟨hg,hu,hv⟩ := weighted_massR h j hN hQ ha hm hc
  have hG : 0 ≤ gain r (h.P j) (h.Q j) L := by unfold gain; positivity
  have hZ := hG.trans hg
  have hS := proj_nn (h.P j) L (carrier (L:ℤ) (axis ω r 0 f))
  have hk := massCost_nn ha
  have hu' := hu.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left het hk)) hZ)
  have hv' := hv.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left het spillCost_pos.le) hZ)
  have hpw : widthCost (h.P j) (exposure h f) ≤ spanFactor*x :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (save hp (by norm_num [c₀]))) (zero_le_one.trans span_ge)
  have hpp : price (h.P j) (exposure h f) ≤ pay*x :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (save hp (by norm_num [c₀]))) pay_pos.le
  have hd := (sharp_diagonalR h reg hf ht he hP hN hQ hbig hs).trans
    (diag_price hG hS hk hx hx' hg hu'
      ((save hp (by norm_num [c₀] : (-0.01:ℝ) ≤ -c₀)).trans het)
      (by positivity : 0 ≤ (h.P j:ℝ)^(-0.504:ℝ))
      ((save hp (by norm_num [c₀])).trans het) (width_pos hp (exposure_nn h f)).le hpw)
  have hr := response_priceR h.γ hG hS hk hx hx' hg hu' hv' hpp
  apply (mul_le_mul_of_nonneg_left (sharp_transferR h reg hf ht he hP hN hQ hb z hz)
    (show 0 ≤ 4*Real.pi^2 by positivity)).trans
  rw [mul_add]
  exact (add_le_add hd hr).trans_eq (by unfold lowCostR x; ring)

end KAM.III.Sharp
