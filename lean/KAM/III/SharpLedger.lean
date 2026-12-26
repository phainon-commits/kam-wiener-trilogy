import KAM.III.SharpDiagTotal
import KAM.III.SharpTransfer

/-! Separate the part paid by observed mass from the part paid by the vanishing error. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

variable {G Z S R e x d₀ d₁ D₀ D₁ K B₀ H : ℝ}

def multCost (a b : ℝ) := a+b+2*a*b

theorem multCost_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ multCost a b := by
  unfold multCost; positivity

theorem mult_cost (hx : 0 ≤ x) (hx' : x ≤ 2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1+a*x)*(1+b*x) ≤ 1+multCost a b*x := by
  unfold multCost
  linarith only [mul_le_mul_of_nonneg_left hx' (show 0 ≤ a*b*x by positivity)]

def diagCost (K : ℝ) := multCost 21 (multCost (2*spanFactor) K + diagBill)

theorem diagCost_nn (hk : 0 ≤ K) : 0 ≤ diagCost K :=
  multCost_nn (by norm_num) (add_nonneg (multCost_nn
    (mul_nonneg (by norm_num) (zero_le_one.trans span_ge)) hk) diagBill_pos.le)

theorem diag_price (hg : 0 ≤ G) (hs : 0 ≤ S) (hk : 0 ≤ K)
    (hx : 0 ≤ x) (hx' : x ≤ 2) (hg' : G ≤ Z) (hs' : G*S ≤ Z*(1+K*x))
    (hd : d₀ ≤ x) (he : 0 ≤ e) (he' : e ≤ x)
    (hw : 0 ≤ d₁) (hw' : d₁ ≤ spanFactor*x) :
    G*(1+21*d₀)*((1+2*d₁)*S+diagBill*e) ≤ Z*(1+diagCost K*x) := by
  have hz := hg.trans hg'
  have hp := zero_le_one.trans span_ge
  have hD := diagBill_pos
  have h₁ : G*((1+2*d₁)*S) ≤ Z*(1+multCost (2*spanFactor) K*x) := by
    rw [mul_left_comm]
    have hw₀ : 1+2*d₁ ≤ 1+(2*spanFactor)*x := by linarith only [hw']
    refine (mul_le_mul hw₀ hs' (by positivity) (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mult_cost hx hx' (by positivity) hk) hz
  have h₂ : G*(diagBill*e) ≤ Z*(diagBill*x) :=
    mul_le_mul hg' (mul_le_mul_of_nonneg_left he' hD.le) (by positivity) hz
  have h₃ := add_le_add h₁ h₂
  rw [← mul_add] at h₃
  have h₄ := multCost_nn (by positivity : 0 ≤ 2*spanFactor) hk
  have h₅ : G*((1+2*d₁)*S+diagBill*e) ≤
      Z*(1+(multCost (2*spanFactor) K+diagBill)*x) := h₃.trans_eq (by ring)
  rw [mul_comm G, mul_assoc]
  refine (mul_le_mul (show 1+21*d₀ ≤ 1+21*x by linarith only [hd]) h₅
    (by positivity) (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mult_cost hx hx' (by norm_num) (by positivity)) hz

end KAM.III.Sharp
