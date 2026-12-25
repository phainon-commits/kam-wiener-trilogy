import KAM.I.Envelope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Exact boundedness tests for the scaled envelopes of Paper I. -/

open Filter Topology
noncomputable section
namespace KAM.I.Envelope

def Z (n : ℕ) (K : ℕ → ℝ) (δ : ℝ) (q : ℕ) : ℝ := H n K q * (q:ℝ)^δ
def rate (n : ℕ) (K : ℕ → ℝ) (δ t : ℝ) : ℝ := D n K t / t^δ

variable {K : ℕ → ℝ} {n q : ℕ} {δ t B : ℝ}

theorem cut_le_rpow (ht : 0 < t) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (q : ℕ) :
    cut t q ≤ t^δ * (q:ℝ)^δ := by
  rw [← Real.mul_rpow ht.le (by positivity)]
  by_cases hq : q = 0
  · subst q
    simp only [Nat.cast_zero, mul_zero, cut]
    exact (min_le_right _ _).trans (Real.rpow_nonneg (by norm_num) _)
  have hx : 0 < t * (q:ℝ) := by positivity
  rcases le_total (t * (q:ℝ)) 1 with h | h
  · simpa only [cut, min_eq_right h, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hx h h1
  · simpa only [cut, min_eq_left h, Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le h h0

theorem Weight.Z_nonneg (h : Weight K) (n : ℕ) (δ : ℝ) (q : ℕ) : 0 ≤ Z n K δ q :=
  mul_nonneg ((h.derived n).nonneg q) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem Weight.rate_nonneg (h : Weight K) (hb : BddAbove (Set.range (H n K)))
    (ht : 0 < t) (δ : ℝ) : 0 ≤ rate n K δ t :=
  div_nonneg (h.D_nonneg hb t) (Real.rpow_nonneg ht.le _)

theorem Weight.high (h : Weight K) (ht : 0 < t) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hz : Z n K δ q ≤ B) : H n K q * cut t q ≤ B * t^δ := by
  calc
    _ ≤ H n K q * (t^δ * (q:ℝ)^δ) :=
      mul_le_mul_of_nonneg_left (cut_le_rpow ht h0 h1 q) ((h.derived n).nonneg q)
    _ = Z n K δ q * t^δ := by unfold Z; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hz (Real.rpow_nonneg ht.le _)

theorem Weight.rate_le (h : Weight K) (ht : 0 < t) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hz : ∀ q, Z n K δ q ≤ B) : rate n K δ t ≤ B := by
  apply (div_le_iff₀ (Real.rpow_pos_of_pos ht δ)).mpr
  exact ciSup_le fun q => h.high ht h0 h1 (hz q)

theorem Weight.test_inv (h : Weight K) (hb : BddAbove (Set.range (H n K)))
    (δ : ℝ) (hq : 0 < q) : Z n K δ q ≤ rate n K δ (q:ℝ)⁻¹ := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hl := h.le_D (t := (q:ℝ)⁻¹) hb q
  have he : cut (q:ℝ)⁻¹ q = 1 := by simp [cut, hq'.ne']
  rw [he, mul_one] at hl
  rw [rate, Real.inv_rpow hq'.le, div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hq'.le _)

theorem inv_nat_to_right : Tendsto (fun q : ℕ => (q:ℝ)⁻¹) atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop

theorem bdd_range_of_eventually_le {f : ℕ → ℝ} (h : ∀ᶠ q in atTop, f q ≤ B) :
    BddAbove (Set.range f) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨C,hC⟩ := ((Set.finite_Iic N).image f).bddAbove
  refine ⟨max B C, ?_⟩
  rintro _ ⟨q,rfl⟩
  rcases le_total N q with hn | hn
  · exact le_max_of_le_left (hN q hn)
  · exact le_max_of_le_right (hC ⟨q,hn,rfl⟩)

/-- The bounded-rate criterion, with the endpoint δ=1 included. -/
theorem Weight.bounded_rate_iff (h : Weight K) (hb : BddAbove (Set.range (H n K)))
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (∃ B, ∀ᶠ t in 𝓝[>] 0, rate n K δ t ≤ B) ↔ BddAbove (Set.range (Z n K δ)) := by
  constructor
  · rintro ⟨B,hB⟩
    apply bdd_range_of_eventually_le (B := B)
    filter_upwards [inv_nat_to_right.eventually hB, eventually_gt_atTop 0] with q hq hq'
    exact (h.test_inv hb δ hq').trans hq
  · rintro ⟨B,hB⟩
    refine ⟨B, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact h.rate_le ht h0 h1 fun q => hB (Set.mem_range_self q)

end KAM.I.Envelope
