import KAM.II.TransferFrame

/-! One arbitrary Fourier shift between the two cohomological inverses. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip KAM.I.Newton
variable {ω J M C ρ : ℝ} {P Q L : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ}

def row (ω ρ : ℝ) (B : Strip.Seq) (i j : ℤ) :=
  weight ρ (i+j) * (chord ω i)⁻¹ * (chord ω (i+j))⁻¹ * ‖B i‖

theorem row_nn (ω ρ : ℝ) (B : Strip.Seq) (i j : ℤ) : 0 ≤ row ω ρ B i j := by
  have hw := weight_pos ρ (i+j)
  unfold row chord
  positivity

theorem damp_nn (ω ρ : ℝ) (i : ℤ) : 0 ≤ damp ω ρ i :=
  mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (weight_pos _ _).le

namespace Frame
variable (h : Frame ω P Q L J M C F B d)
include h

theorem remote {i j : ℤ} (hi : ¬ mainShift L i j) :
    row ω (tiny L) B i j ≤
      100*sourceCost*((P:ℝ)/L)^2*W (thin L) P j *
      (damp ω (tiny L) i * damp ω (tiny L) (i+j)) := by
  let g := (chord ω i)⁻¹ * (chord ω (i+j))⁻¹ * ‖B i‖
  have hg : 0 ≤ g := by unfold g chord; positivity
  have he : row ω (tiny L) B i j = weight (tiny L) (i+j) * g := by
    unfold row g; ring
  rw [he]
  apply (mul_le_mul_of_nonneg_right (weight_shift h.l i j) hg).trans
  have hd := mul_nonneg (weight_pos (thin L) j).le
    (mul_nonneg (damp_nn ω (tiny L) i) (damp_nn ω (tiny L) (i+j)))
  have ht := mul_le_mul_of_nonneg_right (h.omitted hi) hd
  unfold mass damp at ht
  unfold W damp g
  convert ht using 1 <;> first | rfl | ring

theorem central {i j : ℤ} (hi : mainShift L i j) :
    row ω (tiny L) B i j ≤
      2*Real.exp (4*Real.pi)*(d i * d (i+j) * ‖F i‖) := by
  have hx : |(i:ℝ)-L| ≤ (L:ℝ)/4 := by linarith [hi.1,Nat.cast_nonneg (α:=ℝ) L]
  have hv := mul_le_mul (h.costs.cover i hx) (h.costs.cover _ hi.2)
    (inv_nonneg.mpr (norm_nonneg _)) (h.costs.nonneg i)
  have hw := mul_le_mul (short_cost h.l hi.2) hv
    (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _)))
    (Real.exp_pos _).le
  have hb := mul_le_mul hw (h.center i hi.1).2 (norm_nonneg _) (mul_nonneg
    (Real.exp_pos _).le (mul_nonneg (h.costs.nonneg _) (h.costs.nonneg _)))
  unfold row
  convert hb using 1 <;> first | rfl | ring

theorem remote_sum (s : Finset ℤ) (j : ℤ) (hs : ∀ i ∈ s, ¬ mainShift L i j) :
    ∑ i ∈ s, row ω (tiny L) B i j ≤
      100*sourceCost*J^2*(centralScale P Q L)^2*W (thin L) P j := by
  have hh := h.damped.shift (mul_pos h.hj (Nat.cast_pos.mpr h.q)) s j
  have hp := sourceCost_pos
  have hw := W_pos (thin L) P j
  apply (Finset.sum_le_sum (fun i hi => h.remote (hs i hi))).trans
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  unfold centralScale
  ring

theorem central_sum (s : Finset ℤ) (j : ℤ) (hs : ∀ i ∈ s, mainShift L i j) (fine : Bool) :
    ∑ i ∈ s, row ω (tiny L) B i j ≤
      2*Real.exp (4*Real.pi)*C*(centralScale P Q L)^2*allowance fine P Q L F M := by
  apply (Finset.sum_le_sum (fun i hi => h.central (hs i hi))).trans
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (protected_product h.p h.q h.l h.hc h.costs
    h.realmem h.res s j (fun i hi => (hs i hi).1) fine) (by positivity)).trans_eq (by ring)

theorem shift_bound (s : Finset ℤ) (j : ℤ) (fine : Bool) :
    ∑ i ∈ s, row ω (tiny L) B i j ≤
      2*Real.exp (4*Real.pi)*C*(centralScale P Q L)^2*allowance fine P Q L F M +
      100*sourceCost*J^2*(centralScale P Q L)^2*W (thin L) P j := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => mainShift L i j)]
  exact add_le_add (h.central_sum _ j (fun i hi => (Finset.mem_filter.mp hi).2) fine)
    (h.remote_sum _ j (fun i hi => (Finset.mem_filter.mp hi).2))

end Frame
end KAM.II.Transfer
