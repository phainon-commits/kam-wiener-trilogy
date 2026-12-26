import KAM.III.SharpAligned
import KAM.III.SharpCharge
import KAM.II.TransferCount

/-! Fix the exact carrier-to-row ratio for the low diagonal. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem derivative_ratio (hρ : 0 < ρ) (hu : Mem ρ u) (hd : Mem ρ (D u))
    (hL : 0 < L) {i : ℤ} (hi : 0 < i) :
    ‖Transfer.source L u i‖ = (i:ℝ)/L*‖carrier (L:ℤ) u i‖ := by
  have he := congrArg norm (carrier_identity hρ hu hd (L:ℤ) i)
  rw [norm_mul,norm_mul,← Complex.ofReal_intCast,← Complex.ofReal_intCast,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Int.cast_natCast,
    abs_of_nonneg (show (0:ℝ) ≤ L by positivity),abs_of_nonneg (show (0:ℝ) ≤ i by positivity)] at he
  change L * ‖Transfer.source L u i‖ = _ at he
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity : (L:ℝ) ≠ 0),mul_comm]
  exact he

theorem diagonal_row (h : SparsePairs hw) (j : ℕ)
    (hP : 2 ≤ (h.P j:ℝ)) (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (hρ : 0 < ρ) (hu : Mem ρ u) (hd : Mem ρ (D u))
    (hL : 0 < L) (hQ : 8*L < h.Q j) {i : ℤ} (hi : selected (h.P j) L i) :
    4*Real.pi^2*‖diagonal ω (h.P j) L (source L u) true i‖ ≤
      (centralScale (h.P j) (h.Q j) L)^2*(1+21*(h.P j:ℝ)^(-0.01:ℝ))*
        ((L:ℝ)/i*‖carrier (L:ℤ) u i‖) := by
  have hl : (0:ℝ) < L := by positivity
  have hq : 8*(L:ℝ) < h.Q j := by exact_mod_cast hQ
  have hip : 0 < (i:ℝ) := by linarith [(abs_le.mp hi.1).1]
  have hip' : 0 < i := by exact_mod_cast hip
  have hiq : (i:ℝ) ≤ (h.Q j:ℝ)/2 := by linarith [(abs_le.mp hi.1).2]
  have he := aligned_inverse h j hP hs hip' hi.2 hiq
  have hret : retain true (h.P j) L i := ⟨hi.1,fun _ => hi.2⟩
  rw [diagonal_formula,if_pos hret,norm_mul,norm_neg,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← inv_pow,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_eq ?_
  rw [derivative_ratio hρ hu hd hL hip']
  unfold centralScale
  field_simp

end KAM.III.Sharp
