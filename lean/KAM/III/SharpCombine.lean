import KAM.III.SharpLedger
import KAM.III.SharpWeight

/-! Cost of the two normalizations in the weighted column. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def responseCost (K : ℝ) :=
  4*Real.pi^2*transPrice*(pay+pay*(1+2*K)+spillCost)

theorem responseCost_pos {K : ℝ} (hk : 0 ≤ K) : 0 < responseCost K := by
  have ht := transPrice_pos
  have hp := pay_pos
  have hs := spillCost_pos
  unfold responseCost
  positivity

theorem response_price {G Z S R x a K : ℝ}
    (hg : 0 ≤ G) (hs : 0 ≤ S) (hk : 0 ≤ K) (hx : 0 ≤ x) (hx' : x ≤ 2)
    (hg' : G ≤ Z) (hs' : G*S ≤ Z*(1+K*x)) (hr : G*R ≤ Z*(spillCost*x))
    (ha : a ≤ pay*x) :
    4*Real.pi^2*(transPrice*(a+a*S+R)*G) ≤ Z*(responseCost K*x) := by
  have hz := hg.trans hg'
  have hp := pay_pos
  have ht := transPrice_pos
  have h₁ := mul_le_mul ha hg' hg (mul_nonneg hp.le hx)
  have h₂ := mul_le_mul ha (hs'.trans (mul_le_mul_of_nonneg_left (show 1+K*x ≤ 1+2*K by
    linarith only [mul_le_mul_of_nonneg_left hx' hk]) hz)) (mul_nonneg hg hs)
    (mul_nonneg hp.le hx)
  have hv := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) hr)
    (show 0 ≤ 4*Real.pi^2*transPrice by positivity)
  unfold responseCost
  linarith only [hv]

def lowCost (A : ℝ) := diagCost (massCost A) + responseCost (massCost A)

theorem lowCost_pos (ha : 0 ≤ A) : 0 < lowCost A :=
  add_pos_of_nonneg_of_pos (diagCost_nn (massCost_nn ha)) (responseCost_pos (massCost_nn ha))

end KAM.III.Sharp
