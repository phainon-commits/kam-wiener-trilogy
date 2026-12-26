import KAM.II.ResidueOther
import KAM.II.PrefixSum

/-! Sum the full residue profile, and the residual profile after
the distinguished residue is removed. -/
noncomputable section
namespace KAM.II.Window
open KAM.I KAM.I.Strip

variable {ω A : ℝ} {N L : ℕ} (w : Window ω N)

theorem inv_prefix_before :
    (∑ i ∈ Finset.range w.P, ((chord ω i)⁻¹)^2) ≤ spacingConstant * (w.P:ℝ)^2 := by
  obtain ⟨hw,_⟩ := w.genuine
  let S := (Finset.range w.P).image (fun i : ℕ => (i:ℤ))
  have hs : S ⊆ Wiener.indices (w.P-1) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    rw [Wiener.mem_indices,Int.natAbs_natCast]
    have := Finset.mem_range.mp hi
    omega
  have he : (∑ k ∈ S, ((chord ω k)⁻¹)^2) = ∑ i ∈ Finset.range w.P, ((chord ω i)⁻¹)^2 :=
    Finset.sum_image (by intro i _ j _ h; exact Int.ofNat_inj.mp h)
  rw [← he]
  apply (Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; exact sq_nonneg _)).trans
  apply prefix_sum hw (pow_pos w.Ppos 2)
  intro i hi hb
  exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
    (w.inv_before hi (by omega)) _

theorem profile_other (L : ℕ) :
    (∑ i ∈ Finset.range w.P, (if i = 0 then 0 else w.profile L i)^2) ≤
      Real.pi^2*spacingConstant*(w.P:ℝ)^2 := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w.inv_prefix_before (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  by_cases hz : i = 0
  · rw [if_pos hz]
    exact (by simpa using mul_nonneg (sq_nonneg Real.pi) (sq_nonneg ((chord ω i)⁻¹)))
  have hh : (i:ℤ) % w.P = i :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast Finset.mem_range.mp hi)
  rw [if_neg hz,profile,hh,if_neg (by exact_mod_cast hz),mul_pow]

theorem profile_total (L : ℕ) :
    (∑ i ∈ Finset.range w.P, (w.profile L i)^2) ≤
      4*((w.P:ℝ)*w.Q/L)^2 + Real.pi^2*spacingConstant*(w.P:ℝ)^2 := by
  have hf : 0 ∈ Finset.range w.P := Finset.mem_range.mpr w.u.hq
  apply le_trans _ (add_le_add le_rfl (w.profile_other L))
  rw [← Finset.add_sum_erase _ _ hf,← Finset.add_sum_erase _ (fun i : ℕ =>
    (if i = 0 then 0 else w.profile L i)^2) hf,if_pos rfl,zero_pow (by decide : 2 ≠ 0),
    zero_add]
  apply add_le_add
  · rw [profile,Nat.cast_zero,Int.zero_emod,if_pos rfl]
    exact le_of_eq (by ring)
  exact Finset.sum_le_sum fun i hi => by rw [if_neg (Finset.mem_erase.mp hi).1]

end KAM.II.Window
