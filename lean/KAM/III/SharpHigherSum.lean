import KAM.III.SharpLabel

/-! A finite positive majorant for the higher cluster rows. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

theorem rest_row (n : ℕ) (B : Finset ℤ) :
    ∑ j ∈ B, ((n:ℝ)+2)^(-r)*higherWeight (n+2) j ≤
      12*((((n:ℝ)+2)^3)⁻¹) := by
  let y := (n:ℝ)+2
  have hy : 2 ≤ y := by unfold y; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hy' : 1 ≤ y := by linarith
  have hy₀ := zero_lt_one.trans_le hy'
  obtain ⟨hs,hb⟩ := higherWeight_sum (n+2) (by omega)
  push_cast at hb
  have hh := hs.sum_le_tsum B (fun _ _ => inv_nonneg.mpr (sq_nonneg _))
  have hu : ∑ j ∈ B, higherWeight (n+2) j ≤ 12*y^2 :=
    (hh.trans hb).trans (by change 9*y^2+12 ≤ 12*y^2; nlinarith)
  rw [← Finset.mul_sum]
  change y^(-r)*_ ≤ 12*(y^3)⁻¹
  apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans
  have ht := Real.rpow_le_rpow_of_exponent_le hy' (by norm_num [r] : -r ≤ -(5:ℝ))
  apply (mul_le_mul_of_nonneg_right ht (by positivity)).trans
  rw [Real.rpow_neg hy₀.le,Real.rpow_ofNat]
  field_simp
  exact le_rfl

theorem rest_product (A : Finset ℕ) (B : Finset ℤ) :
    ∑ p ∈ A ×ˢ B, ((p.1:ℝ)+2)^(-r)*higherWeight (p.1+2) p.2 ≤ 3 := by
  obtain ⟨hs,hb⟩ := cubic_inverse_tail 2 (by norm_num)
  have ht := hs.sum_le_tsum A (fun _ _ => inv_nonneg.mpr (by positivity))
  have hu := ht.trans hb
  norm_num only [Nat.cast_ofNat] at hu
  rw [Finset.sum_product]
  apply (Finset.sum_le_sum (fun n _ => rest_row n B)).trans
  rw [← Finset.mul_sum]
  linarith only [hu]

theorem rest_image (s : Finset ℤ) (z : ℤ → ℕ × ℤ) (hz : Set.InjOn z s) :
    ∑ i ∈ s, (((z i).1:ℝ)+2)^(-r)*higherWeight ((z i).1+2) (z i).2 ≤ 3 := by
  let A := s.image (fun i => (z i).1)
  let B := s.image (fun i => (z i).2)
  have ht : s.image z ⊆ A ×ˢ B := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨i,hi,rfl⟩,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩
  have hh := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun p : ℕ × ℤ => ((p.1:ℝ)+2)^(-r)*higherWeight (p.1+2) p.2) ht
    (fun _ _ _ => mul_nonneg (by positivity) (inv_nonneg.mpr (sq_nonneg _)))
  rw [Finset.sum_image hz] at hh
  exact hh.trans (rest_product A B)

end KAM.III.Sharp
