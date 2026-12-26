import KAM.II.CentralScale

/-! The weights in the central band have uniformly bounded total mass.
The same estimate on a shifted interval will control the other rows. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

def bandMass (r s : ℝ) := 2^s * (spacingConstant*(1+2^(r-s)))

theorem bandMass_pos (r s : ℝ) : 0 < bandMass r s := by
  have := spacingConstant_pos
  unfold bandMass
  positivity

variable {ω τ γ r s : ℝ} {N L m : ℕ}

theorem translated_prefix (w : Window ω N) (h : Assumptions ω τ γ r s)
    (S : Finset ℕ) (a m : ℕ) (hw : ∀ i ∈ S, ((i:ℤ)-a).natAbs ≤ m) :
    (∑ i ∈ S, ((chord ω ((i:ℤ)-a))⁻¹)^2) ≤
      spacingConstant*((w.Q:ℝ)^2 + rho ω (r-s) N*(m:ℝ)^(r-s)) := by
  let f : ℕ → ℤ := fun i => (i:ℤ)-a
  have hinj : Function.Injective f := by intro i j e; dsimp [f] at e; omega
  have he : S.image f ⊆ Wiener.indices m := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact (Wiener.mem_indices _ _).mpr (hw i hi)
  have hr := h.rho_pos N
  have hQ := w.Qpos
  have hu := prefix_sum (B := m) h.irr
    (by positivity : 0 < (w.Q:ℝ)^2 + rho ω (r-s) N*(m:ℝ)^(r-s)) (fun i hi hb =>
      (w.inv_sq h hi).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hb)
          (by linarith [h.weight])) hr.le)))
  have hz := (Finset.sum_le_sum_of_subset_of_nonneg he
    (f := fun i => ((chord ω i)⁻¹)^2) (fun _ _ _ => sq_nonneg _)).trans hu
  rw [Finset.sum_image hinj.injOn] at hz
  exact hz

namespace Window.Far
variable {w : Window ω N}

theorem total (hl : w.Far (r-s) L) (h : Assumptions ω τ γ r s) :
    (∑ i ∈ centralBand L, centralWeight ω r s N L i) ≤ bandMass r s := by
  have hp := hl.pos
  have hr := h.rho_pos N
  have ht := translated_prefix w h (centralBand L) 0 (2*L) (by
    intro i hi
    simpa using central_le hi)
  simp only [Nat.cast_zero,sub_zero,Nat.cast_mul,Nat.cast_ofNat,
    Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hp.le] at ht
  let R := height ω (r-s) N L
  have hh : 0 < rho ω (r-s) N*(L:ℝ)^(r-s) := hl.height_pos h
  apply (Finset.sum_le_sum (fun i hi => weight_upper h N hl.nat hi)).trans
  rw [← Finset.sum_div,← Finset.mul_sum,div_le_iff₀ hh]
  have hu : (w.Q:ℝ)^2 + rho ω (r-s) N*(2^(r-s)*(L:ℝ)^(r-s)) ≤
      (1+2^(r-s))*R := by
    have hv : (w.Q:ℝ)^2 ≤ R := hl.Q_le h
    dsimp only [R,height] at *
    linarith only [hv]
  apply (mul_le_mul_of_nonneg_left (ht.trans
    (mul_le_mul_of_nonneg_left hu spacingConstant_pos.le)) (by positivity : 0 ≤ (2:ℝ)^s)).trans_eq
  unfold bandMass R height
  ring

end Window.Far
end KAM.II
