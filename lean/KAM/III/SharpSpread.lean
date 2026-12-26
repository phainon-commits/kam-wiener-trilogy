import KAM.III.SharpPacket

/-! Convolution with the excess distance from a narrow frequency band. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def excessRow (L : ℕ) (δ : ℝ) (i : ℤ) :=
  max (|(i:ℝ)-L|-δ*L/2) 0

theorem excess_nn (L : ℕ) (δ : ℝ) (i : ℤ) : 0 ≤ excessRow L δ i :=
  le_max_right _ _

theorem excess_add (L : ℕ) (δ : ℝ) (i k : ℤ) :
    excessRow L δ i ≤ |(k:ℝ)|+excessRow L δ (i-k) := by
  have ht := abs_add_le ((i:ℝ)-k-L) k
  rw [show (i:ℝ)-k-L+k = i-L by ring] at ht
  refine max_le ?_ (add_nonneg (abs_nonneg _) (excess_nn ..))
  have hh : |((i-k:ℤ):ℝ)-L|-δ*L/2 ≤ excessRow L δ (i-k) := le_max_left _ _
  rw [Int.cast_sub] at hh
  linarith only [hh,ht]

theorem first_weight (x : Strip.Seq) (i : ℤ) :
    |(i:ℝ)| *‖x i‖ ≤ ‖D x i‖ := by
  change _ ≤ ‖mode i*x i‖
  rw [norm_mul,norm_mode]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _)
    (by linarith [Real.two_le_pi])) (norm_nonneg _)

theorem excess_conv {δ Y : ℝ} (hu : Mem 0 u) (hd : Mem 0 (D u)) (hf : Mem 0 F)
    (hr : ∀ i, ‖F i‖ ≤ 1) (hy : ∀ i, excessRow L δ i * ‖F i‖ ≤ Y) (i : ℤ) :
    excessRow L δ i * ‖conv u F i‖ ≤ size 0 (D u)+size 0 u*Y := by
  have ht := (weighted_conv (weight_pos 0) (weight_add le_rfl)
    hu.summable hf.summable).1 i
  have hn := excess_nn L δ i
  apply (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ht) hn).trans
  rw [← tsum_mul_left]
  apply ((ht.mul_left _).tsum_le_tsum ?_ (hd.summable.add (hu.summable.mul_right Y))).trans_eq
  · rw [hd.summable.tsum_add (hu.summable.mul_right Y),tsum_mul_right]
    rfl
  intro k
  simp only [norm_mul,mass,weight_real,one_mul]
  refine (mul_le_mul_of_nonneg_right (excess_add L δ i k)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
  have hh := (mul_le_of_le_one_right (mul_nonneg (abs_nonneg (k:ℝ)) (norm_nonneg (u k)))
    (hr (i-k))).trans (first_weight u k)
  exact (le_of_eq (by ring : (|(k:ℝ)|+excessRow L δ (i-k))*(‖u k‖*‖F (i-k)‖) =
    |(k:ℝ)| *‖u k‖*‖F (i-k)‖ + ‖u k‖*(excessRow L δ (i-k)*‖F (i-k)‖))).trans
    (add_le_add hh (mul_le_mul_of_nonneg_left (hy (i-k)) (norm_nonneg _)))

end KAM.III.Sharp
