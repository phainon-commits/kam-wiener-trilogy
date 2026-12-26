import KAM.III.SharpSingleBand

/-! An energy bound for all chords above the cutoff, without counting labels. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

variable {δ : ℝ} {i : ℤ}

def Energy (F : Strip.Seq) : Prop := ∀ s : Finset ℤ, ∑ i ∈ s, ‖F i‖^2 ≤ 1

theorem carrier_energy (hu : Mem ρ u) (hr : RealSeq u) (hp : 0 ≤ ρ) (L : ℕ) :
    Energy (carrier (L:ℤ) u) := by
  intro s
  obtain ⟨hm,ht⟩ := carrier_axis hu hr hp L
  have hg : Mem |(0:ℝ)| (carrier (L:ℤ) u) := by rwa [abs_zero]
  have he (x : ℝ) : ‖eval (carrier (L:ℤ) u) (x+(0:ℝ)*Complex.I)‖ ≤ 1 := by
    simp [ht]
  simpa only [line,Complex.ofReal_zero,zero_mul,wave_zero,mul_one,one_pow] using line_energy hg he s

theorem Energy.row (hF : Energy F) (i : ℤ) : ‖F i‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  simpa only [Finset.sum_singleton,one_pow] using hF {i}

theorem cheap_discard (hp : 0 < P) (F : Strip.Seq)
    (ha : (P:ℝ)^(0.04:ℝ) ≤ Q*chord ω i) :
    ‖flat ω F i‖ ≤ (P:ℝ)^(-0.04:ℝ)*(((chord ω i)⁻¹)^2+(Q:ℝ)^2*‖F i‖^2) := by
  have hp' : 0 < (P:ℝ)^(0.04:ℝ) := by positivity
  have hc : 0 < chord ω i := pos_of_mul_pos_right (hp'.trans_le ha) (Nat.cast_nonneg _)
  have ht : (chord ω i)⁻¹ ≤ (P:ℝ)^(-0.04:ℝ)*Q := by
    rw [Real.rpow_neg (by positivity),← div_eq_inv_mul,← one_div,div_le_div_iff₀ hc hp',one_mul]
    exact ha
  rw [flat_norm,sq,mul_assoc]
  apply (mul_le_mul_of_nonneg_right ht (by positivity)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hv := sq_nonneg ((chord ω i)⁻¹-Q*‖F i‖)
  nlinarith only [hv,sq_nonneg ((chord ω i)⁻¹),sq_nonneg ((Q:ℝ)*‖F i‖)]

theorem band_prefix (hl : 0 < L) (he : δ ≤ 1/16) (hp : PrefixMajorant ω L M r)
    (s : Finset ℤ) (hb : ∀ i ∈ s, InBand L δ i) :
    ∑ i ∈ s, (chord ω i)⁻¹^2 ≤ M^2*3^r := by
  have hl' : (0:ℝ) < L := by positivity
  have hs : s ⊆ Wiener.indices (2*L) := by
    intro i hi
    rw [Wiener.mem_indices,← Nat.cast_le (α:=ℝ),← Int.cast_natCast,Int.natCast_natAbs,
      Int.cast_abs,abs_of_pos ((hb i hi).pos hl he),Nat.cast_mul,Nat.cast_ofNat]
    exact (hb i hi).bounds.2.trans (mul_le_mul_of_nonneg_right (by linarith) hl'.le)
  apply (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ hl'.ne',
    show (1:ℝ)+2 = 3 by norm_num] using hp (2*L) (by omega)

end KAM.III.Sharp
