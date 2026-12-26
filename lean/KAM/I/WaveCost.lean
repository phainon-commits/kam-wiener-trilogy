import KAM.I.WaveBand

/-! A common price for both inversions. -/
noncomputable section
namespace KAM.I.Strip

def waveCost (A d : ℝ) : ℝ := goodUnit A d + 2 * badUnit A

variable {ω A ν L d ρ M H C C' : ℝ} {f g : Seq} {p : ℤ}

theorem LowSum.mono (hs : LowSum ν ρ f C) (he : C ≤ C') : LowSum ν ρ f C' :=
  fun s ht => (hs s ht).trans he

namespace Band

variable (h : Band ω A ν L d)
include h

theorem factor : 1 ≤ L/ν := (one_le_div h.pos).mpr h.vl

theorem price : 2 * badUnit A ≤ waveCost A d :=
  le_add_of_nonneg_left (goodUnit_pos h.expo h.loss).le

theorem price_pos : 0 < waveCost A d :=
  lt_of_lt_of_le (mul_pos two_pos (badUnit_pos _)) h.price

theorem apply_bound (hf : Mem ρ f) (he : Energy ρ f M) (hm : M ≤ C)
    (hb : size ρ f ≤ C * (L/ν)) (hs : LowSum ν ρ f (C/ν)) (back : Bool) :
    Mem (ρ-d/L) (inverse back ω f) ∧
    size (ρ-d/L) (inverse back ω f) ≤ waveCost A d * C * Z ω A ν L := by
  obtain ⟨hmem,ht⟩ := h.total hf he hs back
  have hc := he.1.trans hm
  have hg := goodUnit_pos h.expo h.loss
  have hB := badUnit_pos A
  have hh := h.big
  have hz := h.mid
  have hν := h.pos
  refine ⟨hmem,ht.trans ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ goodUnit A d * Z ω A ν L)
  have h₂ : badUnit A * Z ω A ν ν * size ρ f ≤ badUnit A * C * Z ω A ν L := by
    calc
      _ ≤ badUnit A * Z ω A ν ν * (C * (L/ν)) := by gcongr
      _ = badUnit A * C * (L/ν * Z ω A ν ν) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h.gain (by positivity)
  have h₃ : badUnit A * Z ω A ν ν * ν * (C/ν) ≤ badUnit A * C * Z ω A ν L := by
    rw [mul_assoc _ ν, mul_div_cancel₀ _ hν.ne', mul_right_comm]
    exact mul_le_mul_of_nonneg_left h.mono (by positivity)
  unfold waveCost
  linarith

theorem arbitrary (hf : Mem ρ f) (back : Bool) :
    Mem (ρ-d/L) (inverse back ω f) ∧
    size (ρ-d/L) (inverse back ω f) ≤ waveCost A d * (ν * size ρ f) * Z ω A ν L := by
  have he := le_mul_of_one_le_left (size_nonneg ρ f) h.v
  refine h.apply_bound hf hf.energy he
    (he.trans (le_mul_of_one_le_right ((size_nonneg _ _).trans he) h.factor)) ?_ back
  rw [mul_div_cancel_left₀ _ h.pos.ne']
  exact hf.low_sum ν

theorem low_first (hh : Transport p f g) (hp : L/2 ≤ |(p:ℝ)|)
    (hf : LowSum ν ρ f (C/ν)) :
    LowSum ν (ρ-d/L) (solveMinus ω g) (waveCost A d * C * Z ω A ν L / ν) := by
  have hv := h.pos
  have hp' : 0 < |(p:ℝ)| := by linarith [h.Lpos]
  have hB := badUnit_pos A
  have hz := h.mid
  have hZ := h.big
  have factor : badUnit A * Z ω A ν ν * ν / |(p:ℝ)| ≤ waveCost A d * Z ω A ν L := by
    rw [div_le_iff₀ hp']
    have he : ν ≤ 2 * |(p:ℝ)| := by linarith [h.vl]
    calc
      _ ≤ badUnit A * Z ω A ν L * (2 * |(p:ℝ)|) := by gcongr; exact h.mono
      _ = 2 * badUnit A * Z ω A ν L * |(p:ℝ)| := by ring
      _ ≤ _ := by gcongr; exact h.price
  have hrow (i : ℤ) (hi : i ∈ low ν) :
      mass (ρ-d/L) (solveMinus ω g) i ≤ waveCost A d * Z ω A ν L * mass ρ f i := by
    have hi' : 0 < |(i:ℝ)| := abs_pos.mpr (by exact_mod_cast hi.1)
    refine (inverse_le true ω ρ h.shift.le g hi.1).trans ?_
    refine (mul_le_mul_of_nonneg_right (low_bound h.irr h.bdd h.expo h.pos hi)
      (mass_nonneg _ _ _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right factor (mass_nonneg _ _ _))
    rw [show mass ρ g i = |(i:ℝ)| * mass ρ f i / |(p:ℝ)| from
      (eq_div_iff hp'.ne').mpr ((mul_comm _ _).trans (hh.main_row ρ i))]
    exact le_of_eq (by field_simp)
  intro s hs
  have hc' := mul_pos h.price_pos h.big
  calc
    _ ≤ ∑ i ∈ s, waveCost A d * Z ω A ν L * mass ρ f i / |(i:ℝ)| := by
      exact Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_right (hrow i (hs i hi)) (abs_nonneg _)
    _ = waveCost A d * Z ω A ν L * ∑ i ∈ s, mass ρ f i / |(i:ℝ)| := by
      simp only [Finset.mul_sum,mul_div_assoc]
    _ ≤ waveCost A d * Z ω A ν L * (C/ν) := mul_le_mul_of_nonneg_left (hf s hs) hc'.le
    _ = _ := by ring

end Band
end KAM.I.Strip
