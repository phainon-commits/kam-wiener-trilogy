import KAM.I.Spacing

/-! Summation of small-divisor squares on a collection of frequencies.
Widths and block radii need not be exact reciprocals. -/
noncomputable section
namespace KAM.I.Strip

def BlockBound (ω a L Y : ℝ) (S : Set ℤ) : Prop :=
  ∀ (j : ℕ) (s : Finset ℤ), (∀ k ∈ s, k ∈ S) →
    (∀ k ∈ s, |(k:ℝ)| ≤ ((j:ℝ)+1)*L) →
      ∑ k ∈ s, (chord ω k)⁻¹ ^ 2 ≤ Y * ((j:ℝ)+1) ^ a

def damp (ω σ : ℝ) (k : ℤ) : ℝ := (chord ω k)⁻¹ * weight (-σ) k

def decayCost (a c : ℝ) : ℝ :=
  1 + rate a c * Real.exp c * (1 - Real.exp (-c))⁻¹

variable {a c L Y ω σ : ℝ} {S : Set ℤ}

theorem decayCost_pos (ha : 0 ≤ a) (hc : 0 < c) : 0 < decayCost a c := by
  have hr : 0 < 1 - Real.exp (-c) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold decayCost rate
  positivity

theorem block_power (ha : 0 ≤ a) (hc : 0 < c) (j : ℕ) :
    ((j:ℝ)+1) ^ a * Real.exp (-2*c*j) ≤ rate a c * Real.exp c * Real.exp (-c)^j := by
  have hp : 0 < (j:ℝ)+1 := by positivity
  have ht := power_exp ha (mul_pos hc hp).le
  rw [Real.mul_rpow hc.le hp.le] at ht
  have h : ((j:ℝ)+1) ^ a ≤ rate a c * Real.exp (c * ((j:ℝ)+1)) := by
    unfold rate
    rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    exact ht
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
  rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul, mul_assoc (rate _ _) (Real.exp c), ← Real.exp_add]
  congr 2
  ring

theorem block_weight (hc : 0 < c) (hL : 0 < L) (hs : c / L ≤ σ)
    (k : ℤ) (j : ℕ) (h : (j:ℝ) ≤ |(k:ℝ)| / L) :
    (weight (-σ) k)^2 ≤ Real.exp (-2*c*j) := by
  have hk : c * j ≤ σ * |(k:ℝ)| := by
    apply (mul_le_mul_of_nonneg_left h hc.le).trans
    rw [← mul_div_assoc, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have h0 : 0 ≤ σ := (div_pos hc hL).le.trans hs
  unfold weight
  rw [sq, ← Real.exp_add, Real.exp_le_exp]
  have hp := mul_le_mul_of_nonneg_right Real.two_le_pi (mul_nonneg h0 (abs_nonneg (k:ℝ)))
  nlinarith only [hp,hk,mul_nonneg hc.le (Nat.cast_nonneg j)]

theorem BlockBound.damped (h : BlockBound ω a L Y S) (ha : 0 ≤ a) (hc : 0 < c)
    (hL : 0 < L) (hY : 0 ≤ Y) (hs : c/L ≤ σ)
    (s : Finset ℤ) (hz : ∀ k ∈ s, k ∈ S) :
    ∑ k ∈ s, (damp ω σ k)^2 ≤ Y * decayCost a c := by
  let J := fun k : ℤ => ⌊|(k:ℝ)| / L⌋₊
  have hp : 0 ≤ rate a c := by unfold rate; positivity
  let A := Y * (rate a c * Real.exp c)
  have hA : 0 ≤ A := by unfold A; positivity
  have hb (j : ℕ) :
      ∑ k ∈ s with J k = j, (damp ω σ k)^2 ≤ A * Real.exp (-c)^j := by
    let t := s.filter fun k => J k = j
    have ht (k : ℤ) (hk : k ∈ t) : k ∈ s ∧ J k = j := Finset.mem_filter.mp hk
    have hr (k : ℤ) (hk : k ∈ t) : |(k:ℝ)| ≤ ((j:ℝ)+1)*L := by
      rw [← (ht k hk).2, ← div_le_iff₀ hL]
      exact (Nat.lt_floor_add_one _).le
    have hh := h j t (fun k hk => hz k (ht k hk).1) hr
    calc
      _ ≤ ∑ k ∈ t, (chord ω k)⁻¹^2 * Real.exp (-2*c*j) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [damp, mul_pow]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply block_weight hc hL hs
        rw [← (ht k hk).2]
        exact Nat.floor_le (by positivity)
      _ ≤ Y * ((j:ℝ)+1)^a * Real.exp (-2*c*j) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_assoc]
        unfold A
        rw [mul_assoc Y (rate _ _ * _)]
        exact mul_le_mul_of_nonneg_left (block_power ha hc j) hY
  have hg := hasSum_geometric_of_lt_one (Real.exp_pos (-c)).le
    (Real.exp_lt_one_iff.mpr (by linarith : -c < 0))
  rw [← Finset.sum_fiberwise_of_maps_to (g := J) (t := s.image J)
    (fun _ hk => Finset.mem_image_of_mem J hk)]
  apply (Finset.sum_le_sum fun j _ => hb j).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left ((hg.summable.sum_le_tsum (s.image J) (fun n _ => pow_nonneg (Real.exp_pos _).le n)).trans_eq hg.tsum_eq) hA).trans
  unfold A decayCost
  rw [mul_assoc Y]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hY

end KAM.I.Strip
