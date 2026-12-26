import KAM.III.SharpSpread

/-! Absorption outside the relative band. The bound decays with L even for an unbounded carrier. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem outside_row {δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hρ : 0 < ρ) (hu : Mem ρ u) (hd : Mem ρ (D u)) (hr : RealSeq u)
    (he : size 0 (D u) ≤ δ/4) (hc : Mem 0 (D (D u))) (hb : size 0 (D (D u)) ≤ M)
    (i : ℤ) (hi : δ*L ≤ |(i:ℝ)-L|) :
    ‖carrier (L:ℤ) u i‖ ≤ 8*M/(δ^2*L) := by
  let g := carrier (L:ℤ) u
  let Y := ⨆ k, excessRow L δ k * ‖g k‖
  have hm := (size_nonneg _ _).trans hb
  have hl : (0:ℝ) < L := by positivity
  have hbig : BddAbove (Set.range fun k => excessRow L δ k * ‖g k‖) := by
    refine ⟨L*size ρ (D u),Set.forall_mem_range.mpr (fun k => ?_)⟩
    refine le_trans ?_ (transport_bound hρ hu hd hr L k)
    exact mul_le_mul_of_nonneg_right (max_le (sub_le_self _ (by positivity)) (abs_nonneg _))
      (norm_nonneg _)
  have hy (k : ℤ) : excessRow L δ k * ‖g k‖ ≤ Y := le_ciSup hbig k
  have hy₀ : 0 ≤ Y := (mul_nonneg (excess_nn ..) (norm_nonneg _)).trans (hy i)
  have hmax : Y ≤ (M+(δ/4)*Y)/(δ/2) := by
    apply ciSup_le
    intro k
    rw [le_div_iff₀ (by positivity)]
    by_cases hk : |(k:ℝ)-L| ≤ δ*L/2
    · rw [excessRow,max_eq_right (sub_nonpos.mpr hk),zero_mul,zero_mul]
      positivity
    have hk' := excess_conv (hd.restrict hρ.le).1 hc ((mem_carrier hu hρ.le
      (L:ℤ)).restrict hρ.le).1 (carrier_row hu hr hρ.le L) hy k
    have ht := hk'.trans (add_le_add hb (mul_le_mul_of_nonneg_right he hy₀))
    have heq := transport_identity hρ hu hd (L:ℤ) k
    rw [Int.cast_natCast,abs_of_pos hl] at heq
    apply le_of_mul_le_mul_left _ hl
    have h₁ := mul_le_mul_of_nonneg_right (not_le.mp hk).le
      (mul_nonneg (excess_nn L δ k) (norm_nonneg (g k)))
    unfold g at h₁ ⊢
    linarith only [h₁,congrArg (excessRow L δ k * ·) heq,mul_le_mul_of_nonneg_left ht hl.le]
  rw [le_div_iff₀ (by positivity)] at hmax
  have hsmall : δ*Y ≤ 4*M := by linarith only [hmax]
  have h₁ : δ*L/2 ≤ excessRow L δ i :=
    (by linarith only [hi] : δ*L/2 ≤ |(i:ℝ)-L|-δ*L/2).trans (le_max_left _ _)
  have h₂ := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans (hy i)) hδ.le
  rw [le_div_iff₀ (by positivity)]
  unfold g at h₂
  linarith only [h₂,hsmall]

end KAM.III.Sharp
