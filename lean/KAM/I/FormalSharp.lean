import KAM.I.CoeffExpansion
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace KAM.I.Coeff

/-- The positive top Fourier row of the one-cosine tree model contains
the star with b low leaves. Frequencies here are integers and derivatives
are rescaled by 2π. -/
theorem one_cosine_star_lower (d : ℕ → ℝ) (b : ℕ) :
    let A := fun k => (d k^2)⁻¹
    let c := fun _ : ℕ => (1/2 : ℝ)
    A (b+1) * (1/2) / (b.factorial : ℝ) * (A 1*(1/2))^b ≤
      ‖∑ t ∈ Packet.positiveTerms 1 b, t.weight A c‖ := by
  dsimp only
  have h := Packet.positiveTreeSum_ge_star (fun k => (d k^2)⁻¹)
    (fun _ => (1/2:ℝ)) 1 b (by decide)
    (fun k => inv_nonneg.mpr (sq_nonneg _)) (fun _ => by norm_num)
  simpa [Nat.add_comm] using h

/-- If the two divisors of the star are at most D, the starred coefficient
grows as at least D⁻²⁽ᵇ⁺¹⁾ with the explicit fixed-order constant. -/
theorem one_cosine_star_sharp (d : ℕ → ℝ) (b : ℕ) (D : ℝ)
    (h₁ : 0 < d 1) (h₂ : 0 < d (b+1))
    (h₁' : d 1 ≤ D) (h₂' : d (b+1) ≤ D) :
    let A := fun k => (d k^2)⁻¹
    let c := fun _ : ℕ => (1/2 : ℝ)
    ((D^2)⁻¹*(1/2))^(b+1) / (b.factorial : ℝ) ≤
      ‖∑ t ∈ Packet.positiveTerms 1 b, t.weight A c‖ := by
  dsimp only
  have hD : 0 < D := h₁.trans_le h₁'
  have invBound (x : ℝ) (hx : 0 < x) (hx' : x ≤ D) : (D^2)⁻¹ ≤ (x^2)⁻¹ :=
    inv_le_inv₀ (by positivity) (by positivity) |>.mpr (pow_le_pow_left₀ hx.le hx' 2)
  have hA : 0 ≤ (D^2)⁻¹*(1/2:ℝ) := by positivity
  have hl := mul_le_mul_of_nonneg_right (invBound _ h₂ h₂') (by norm_num : 0 ≤ (1/2:ℝ))
  have hm := mul_le_mul_of_nonneg_right (invBound _ h₁ h₁') (by norm_num : 0 ≤ (1/2:ℝ))
  refine le_trans ?_ (one_cosine_star_lower d b)
  rw [pow_succ]
  have eq : ((D^2)⁻¹*(1/2 : ℝ))^b*((D^2)⁻¹*(1/2 : ℝ))/(b.factorial : ℝ) =
    (((D^2)⁻¹*(1/2 : ℝ))/(b.factorial : ℝ))*((D^2)⁻¹*(1/2 : ℝ))^b := by ring
  rw [eq]
  exact mul_le_mul
    (div_le_div_of_nonneg_right hl (by positivity))
    (pow_le_pow_left₀ hA hm b) (by positivity) (by positivity)

end KAM.I.Coeff

