import KAM.II.PickBand

/-! In the inverse phase, derivative energy pays for the missing
part of the absolute sum at a cost of order the square root of t. -/
noncomputable section
namespace KAM.II.Pick
open I I.Strip Transfer Packet

def tailCap (c D γ : ℝ) := (c/2)^2 / (180*D^2*(γ⁻¹)^2)

variable {k q P i : ℕ} {t c D γ W : ℝ} {ψ d : ℝ → ℝ} {F : ℕ → Strip.Seq}

theorem tailCap_pos (hc : 0 < c) (hd : 0 < D) (hg : 0 < γ) : 0 < tailCap c D γ := by
  unfold tailCap
  positivity

theorem tail_bound (hq : 0 < q) (hk : 10*q ≤ k) (hi : i ≤ 3*k)
    (hw : 0 ≤ W) (hw' : (q:ℝ)*W ≤ (γ⁻¹)^2) (hg : 0 < γ)
    (hc : 0 < c) (hd : 0 < D) (ht : 0 < t) (hu : t ≤ tailCap c D γ) :
    Real.sqrt (12/radius k q) * (D*(t/2*(i:ℝ)*W)) ≤
      (c/2)*Real.sqrt (t/2*(i:ℝ)*W) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hq' : 0 < (q:ℝ) := by positivity
  let X := t/2*(i:ℝ)*W
  have hx : 0 ≤ X := by unfold X;positivity
  have hr : 0 < radius k q := by unfold radius;positivity
  have he : 12/radius k q * (D^2 * X) ≤ (c/2)^2 := by
    have hu' := (le_div_iff₀ (show 0 < 180*D^2*(γ⁻¹)^2 by positivity)).mp hu
    have hb := mul_le_mul_of_nonneg_left hw' (show 0 ≤ 180*D^2*t by positivity)
    have hi' : (i:ℝ) ≤ 3*k := by exact_mod_cast hi
    have ha := mul_le_mul_of_nonneg_left hi' (show 0 ≤ 60*D^2*t*(q:ℝ)*W by positivity)
    rw [radius,div_div_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hk']
    unfold X
    linarith only [ha,mul_le_mul_of_nonneg_right hb hk'.le,
      mul_le_mul_of_nonneg_right hu' hk'.le]
  change Real.sqrt _ * (D*X) ≤ (c/2)*Real.sqrt X
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow D,mul_pow (c/2),Real.sq_sqrt (by positivity),Real.sq_sqrt hx]
  linarith only [mul_le_mul_of_nonneg_right he hx]

theorem row (hq : 0 < q) (hk : 10*q ≤ k) (hl : 2*k ≤ i) (hi : i ≤ 3*k)
    (hP : P ∣ i) (hw : 0 ≤ W) (hw' : (q:ℝ)*W ≤ (γ⁻¹)^2) (hg : 0 < γ)
    (hc : 0 < c) (hD : 0 < D) (ht : 0 < t) (hu : t ≤ tailCap c D γ)
    (hd : ∀ x, HasDerivAt ψ (d x) x) (hd' : Continuous d)
    (hp : Function.Periodic (fun x => waveR (ψ x)) 1)
    (hb : ∀ x, |d x| ≤ D*(t/2*(i:ℝ)*W))
    (hm : c*Real.sqrt (t/2*(i:ℝ)*W) ≤ ∑' j : ℤ, ‖packetFourier ψ j‖)
    (hr : Backward q i ψ F) :
    Real.sqrt (t*(k:ℝ)*W) ≤ (6/c) * ∑ L ∈ carriers (Nat.gcd q P) k, pick P L (F L) i := by
  have hx : 1 ≤ radius k q := (one_le_div (by positivity)).mpr (by exact_mod_cast hk)
  have he := (hm.trans (tail_core hd hd' hp hb hx)).trans
    (add_le_add (reverse_sum hr (by omega) hq hl hi hP)
      (tail_bound hq hk hi hw hw' hg hc hD ht hu))
  have hs : t*k*W ≤ t/2*(i:ℝ)*W := by
    apply mul_le_mul_of_nonneg_right _ hw
    linarith only [mul_le_mul_of_nonneg_left (show 2*(k:ℝ) ≤ i by exact_mod_cast hl) ht.le]
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith only [he,mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) hc.le]

end KAM.II.Pick
