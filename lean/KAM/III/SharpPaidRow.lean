import KAM.III.SharpDiagonal
import KAM.III.SharpOffBand

/-! A uniform error per retained row with the exact unweighted coefficient on the main term. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem row_recenter {δ E : ℝ} (hd : 0 < δ) (he : 0 ≤ E)
    (hL : 0 < L) (hf : ∀ i : ℤ, δ*L ≤ |(i:ℝ)-L| → ‖F i‖ ≤ E)
    {i : ℤ} (hi : selected P L i) :
    (L:ℝ)/i*‖F i‖ ≤ (1+2*δ)*‖F i‖ + 2*E := by
  have hl : (0:ℝ) < L := by positivity
  have hip : 0 < (i:ℝ) := by linarith [(abs_le.mp hi.1).1]
  have h₀ : (L:ℝ) ≤ 2*(i:ℝ) := by linarith [(abs_le.mp hi.1).1]
  rcases le_total (δ*L) |(i:ℝ)-L| with ht|ht
  · have h₁ := (div_le_iff₀ hip).mpr h₀
    exact (mul_le_mul h₁ (hf i ht) (norm_nonneg _) (by norm_num)).trans
      (le_add_of_nonneg_left (by positivity))
  have hx : (L:ℝ)/i ≤ 1+2*δ := (div_le_iff₀ hip).mpr (by
    linarith only [(abs_le.mp ht).1,mul_le_mul_of_nonneg_left h₀ hd.le])
  exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

theorem diagonal_paid (h : SparsePairs hw) (j : ℕ)
    (hP : 2 ≤ (h.P j:ℝ)) (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (hρ : 0 < ρ) (hu : Mem ρ u) (hd : Mem ρ (D u)) (hL : 0 < L) (hQ : 8*L < h.Q j)
    {δ E : ℝ} (hδ : 0 < δ) (he : 0 ≤ E)
    (hf : ∀ i : ℤ, δ*L ≤ |(i:ℝ)-L| → ‖carrier (L:ℤ) u i‖ ≤ E) (i : ℤ) :
    4*Real.pi^2*‖diagonal ω (h.P j) L (source L u) true i‖ ≤
      (centralScale (h.P j) (h.Q j) L)^2*(1+21*(h.P j:ℝ)^(-0.01:ℝ))*
        ((1+2*δ)*pick (h.P j) L (carrier (L:ℤ) u) i+2*E) := by
  by_cases hi : selected (h.P j) L i
  · rw [pick,if_pos hi]
    exact (diagonal_row h j hP hs hρ hu hd hL hQ hi).trans
      (mul_le_mul_of_nonneg_left (row_recenter hδ he hL hf hi) (by positivity))
  have hr : ¬ retain true (h.P j) L i := fun hh => hi ⟨hh.1,hh.2 rfl⟩
  rw [diagonal_formula,if_neg hr,norm_zero,mul_zero,pick,if_neg hi,mul_zero,zero_add]
  positivity

end KAM.III.Sharp
