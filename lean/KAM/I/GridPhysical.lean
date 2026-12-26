import KAM.I.JetMixed
import KAM.I.Arithmetic

/-! Star constants with the actual inverse radii, including the second
radius cancellation and the real cosine factors. -/
noncomputable section
namespace KAM.I.Jet
open Strip
open Wiener (L1)

def gridConstant (ω u : ℝ) (m : ℕ) := 1/2 * (2*Real.pi*(gap ω 1/(4*u)))^m

theorem gridConstant_pos {ω u : ℝ} (hω : Irrational ω) (hu : 0 < u) (m : ℕ) :
    0 < gridConstant ω u m := by
  have hp := chord_pos hω (show (1:ℤ) ≠ 0 by decide)
  unfold gridConstant gap
  positivity

theorem read_lower (s : ℝ) (a : L1) {q : ℕ} (hq : 0 < q) :
    (q:ℝ)^s * ‖read s a q‖ ≤ ‖a‖ := by
  rw [← Wiener.weight_of_nat hq,read,Wiener.mul_norm_coeff (Wiener.weight_pos s)]
  exact Wiener.norm_apply_le a _

theorem normalized_star {u v : ℝ} (ω r s : ℝ) (hu : 0 < u) (hv : 0 < v)
    {p q m : ℕ} (hq : 0 < q) (h : q ≤ 2*p) :
    gridConstant ω u m * K ω (r-s) q ≤
      (m.factorial:ℝ) * ((q:ℝ)^s * (v * ((2*Real.pi)^m *
        (gap ω q*(((q:ℝ)^(-r)/(2*v))*
        (((p:ℝ)*(gap ω 1*(1/(2*(u*q)))))^m / m.factorial)))))) := by
  have hd := gap_nonneg ω 1
  have hq' : 0 < (q:ℝ) := by positivity
  have hp : (q:ℝ) ≤ 2*p := by exact_mod_cast h
  have hs : gap ω 1/(4*u) ≤ (p:ℝ)*(gap ω 1*(1/(2*(u*q)))) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hp hd]
  have he : K ω (r-s) q = (q:ℝ)^s * (q:ℝ)^(-r) * gap ω q := by
    rw [K,gap,← Real.rpow_add hq',div_eq_mul_inv,show -(r-s)=s+(-r) by ring]
  have hk := K_nonneg ω (r-s) q
  unfold gridConstant
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*Real.pi)) m)
      (by norm_num : (0:ℝ) ≤ 1/2)) hk).trans
  rw [he,mul_pow]
  exact le_of_eq (by field_simp)

end KAM.I.Jet
