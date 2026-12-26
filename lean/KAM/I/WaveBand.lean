import KAM.I.WavePacket

/-! A single inversion with an energy term, a Wiener term and a weighted
low-row term. This bound can be used twice with different input norms. -/
noncomputable section
namespace KAM.I.Strip

structure Band (ω A ν L d : ℝ) : Prop where
  irr : Irrational ω
  bdd : BddAbove (Set.range (K ω A))
  v : 1 ≤ ν
  vl : ν ≤ L
  loss : 0 < d

def LowSum (ν ρ : ℝ) (f : Seq) (H : ℝ) : Prop :=
  ∀ s : Finset ℤ, (∀ i ∈ s, i ∈ low ν) → ∑ i ∈ s, mass ρ f i / |(i:ℝ)| ≤ H

variable {ω A ν L d ρ M H σ : ℝ} {f g : Seq}

theorem Mem.partial_le (hf : Mem ρ f) (s : Finset ℤ) :
    ∑ i ∈ s, mass ρ f i ≤ size ρ f :=
  hf.summable.sum_le_tsum s (fun _ _ => mass_nonneg _ _ _)

theorem Mem.low_sum (hf : Mem ρ f) (ν : ℝ) : LowSum ν ρ f (size ρ f) := by
  intro s hs
  apply le_trans _ (hf.partial_le s)
  exact Finset.sum_le_sum fun i hi =>
    div_le_self (mass_nonneg _ _ _) (by exact_mod_cast Int.one_le_abs (hs i hi).1)

theorem inverse_le (back : Bool) (ω ρ : ℝ) (hσ : 0 ≤ σ) (f : Seq) {i : ℤ} (hi : i ≠ 0) :
    mass (ρ-σ) (inverse back ω f) i ≤ (chord ω i)⁻¹ * mass ρ f i := by
  rw [mass_inverse _ _ _ _ _ hi]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (inv_nonneg.mpr (norm_nonneg _)) (by simpa using weight_mono (show -σ ≤ 0 by linarith) i)) (mass_nonneg _ _ _)

namespace Band

variable (h : Band ω A ν L d)
include h

theorem pos : 0 < ν := zero_lt_one.trans_le h.v
theorem Lpos : 0 < L := h.pos.trans_le h.vl
theorem expo : 0 ≤ A := le_trans (by norm_num) (K_exponent h.irr h.bdd)
theorem mid : 0 < Z ω A ν ν := Z_pos h.irr h.bdd ν h.pos
theorem big : 0 < Z ω A ν L := Z_pos h.irr h.bdd ν h.Lpos
theorem mono : Z ω A ν ν ≤ Z ω A ν L := Z_mono ω ν h.expo h.pos.le h.vl
theorem shift : 0 < d/L := div_pos h.loss h.Lpos

theorem gain : L/ν * Z ω A ν ν ≤ Z ω A ν L := by
  have hh : 1 ≤ L/ν := (one_le_div h.pos).mpr h.vl
  have ha := K_exponent h.irr h.bdd
  have he : L/ν ≤ (L/ν)^(A/2) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hh (show 1 ≤ A/2 by linarith)
  refine (mul_le_mul_of_nonneg_right he h.mid.le).trans_eq ?_
  rw [← Z_mul _ _ _ (zero_le_one.trans hh) h.pos.le,div_mul_cancel₀ _ h.pos.ne']

theorem total (hf : Mem ρ f) (he : Energy ρ f M) (hs : LowSum ν ρ f H) (back : Bool) :
    Mem (ρ-d/L) (inverse back ω f) ∧
    size (ρ-d/L) (inverse back ω f) ≤
      goodUnit A d * Z ω A ν L * M + badUnit A * Z ω A ν ν * size ρ f +
        (badUnit A * Z ω A ν ν * ν) * H := by
  classical
  let B := badUnit A * Z ω A ν ν
  let u := inverse back ω f
  let v := (good ω A ν).indicator u
  have hB : 0 < B := mul_pos (badUnit_pos _) h.mid
  have hz := mul_pos hB h.pos
  have hg : Mem (ρ-d/L) v ∧ size (ρ-d/L) v ≤ goodUnit A d * Z ω A ν L * M := by
    rw [goodUnit,mul_assoc (blockFactor _ _) _ (Z _ _ _ _)]
    exact good_inverse h.irr h.bdd h.expo h.v h.vl h.loss le_rfl he back
  let lowRow := fun i : ℤ => if i ∈ low ν then mass ρ f i / |(i:ℝ)| else 0
  have point (i : ℤ) : mass (ρ-d/L) u i ≤
      mass (ρ-d/L) v i + B * mass ρ f i + B*ν * lowRow i := by
    have h₀ := mass_nonneg (ρ-d/L) v i
    have h₁ := mul_nonneg hB.le (mass_nonneg ρ f i)
    have h₂ : 0 ≤ B*ν * lowRow i :=
      mul_nonneg hz.le (by unfold lowRow; split; exact div_nonneg (mass_nonneg _ _ _) (abs_nonneg _); exact le_rfl)
    by_cases hi : i = 0
    · rw [hi] at h₀ h₁ h₂ ⊢
      simp only [u,inverse_zero,mass,norm_zero,mul_zero]
      exact add_nonneg (add_nonneg h₀ h₁) h₂
    have ht : i ∈ good ω A ν ∪ middle ω A ν ∪ low ν := by
      rw [(three_sets ω A ν).2.2.2]
      exact hi
    rcases ht with (hi' | hi') | hi'
    · have hx : mass (ρ-d/L) v i = mass (ρ-d/L) u i := by
        rw [mass,show v i = u i from Set.indicator_of_mem hi' u]
        rfl
      linarith
    · have hh := (inverse_le back ω ρ h.shift.le f hi).trans
        (mul_le_mul_of_nonneg_right (middle_bound h.irr h.pos.le hi') (mass_nonneg _ _ _))
      exact hh.trans ((le_add_of_nonneg_left h₀).trans (le_add_of_nonneg_right h₂))
    · refine (inverse_le back ω ρ h.shift.le f hi).trans ?_
      refine (mul_le_mul_of_nonneg_right (low_bound h.irr h.bdd h.expo h.pos hi')
        (mass_nonneg _ _ _)).trans ?_
      refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg h₀ h₁))
      unfold lowRow B
      rw [if_pos hi',div_mul_eq_mul_div,mul_div_assoc]
  have fin (s : Finset ℤ) : ∑ i ∈ s, mass (ρ-d/L) u i ≤
      goodUnit A d * Z ω A ν L * M + B * size ρ f + B*ν * H := by
    have ht : ∑ i ∈ s, lowRow i ≤ H := by
      unfold lowRow
      rw [← Finset.sum_filter]
      exact hs _ (fun i hi => (Finset.mem_filter.mp hi).2)
    refine (Finset.sum_le_sum fun i (_ : i ∈ s) => point i).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    exact add_le_add (add_le_add ((hg.1.partial_le s).trans hg.2)
      (mul_le_mul_of_nonneg_left (hf.partial_le s) hB.le)) (mul_le_mul_of_nonneg_left ht hz.le)
  exact ⟨summable_of_sum_le (mass_nonneg _ _) fin,Real.tsum_le_of_sum_le (mass_nonneg _ _) fin⟩

end Band
end KAM.I.Strip
