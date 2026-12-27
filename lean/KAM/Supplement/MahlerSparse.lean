import KAM.Supplement.MahlerDerivative
import Mathlib.Algebra.Polynomial.Reverse

/-! A sparse coefficient estimate from the derivative inequality.
Conjugate reciprocation preserves Mahler measure and removes any initial gap. -/
noncomputable section
open Polynomial ComplexConjugate
open scoped Polynomial
namespace KAM.Supplement.Mahler

def turn (p : ℂ[X]) : ℂ[X] := p.reverse.map (starRingEnd ℂ)

lemma turn_card (p : ℂ[X]) : (turn p).support.card ≤ p.support.card := by
  refine Finset.card_le_card_of_injOn (revAt p.natDegree) ?_ (revAt p.natDegree).injective.injOn
  intro i hi
  rw [Finset.mem_coe, mem_support_iff, turn, coeff_map, coeff_reverse] at hi
  rw [Finset.mem_coe, mem_support_iff]
  exact fun h => hi (by rw [h, map_zero])

lemma turn_zero {p : ℂ[X]} (hp : p ≠ 0) : (turn p).coeff 0 ≠ 0 := by
  rw [turn, coeff_map, coeff_zero_reverse, ← norm_pos_iff, Complex.norm_conj, norm_pos_iff]
  exact leadingCoeff_ne_zero.mpr hp

lemma turn_coeff {p : ℂ[X]} {i : ℕ} (hi : i ≤ p.natDegree) :
    ‖(turn p).coeff (p.natDegree - i)‖ = ‖p.coeff i‖ := by
  rw [turn, coeff_map, Complex.norm_conj, coeff_reverse, ← revAt_le hi, revAt_invol]

lemma turn_norm (p : ℂ[X]) {z : ℂ} (hz : ‖z‖ = 1) : ‖(turn p).eval z‖ = ‖p.eval z‖ := by
  have hz0 : conj z ≠ 0 := norm_pos_iff.mp (by rw [Complex.norm_conj,hz]; exact one_pos)
  let : Invertible (conj z) := invertibleOfNonzero hz0
  have hz' : ⅟(conj z) = z := by
    rw [invOf_eq_inv, inv_eq_of_mul_eq_one_left]
    rw [Complex.mul_conj, ← Complex.sq_norm, hz, one_pow, Complex.ofReal_one]
  have e := congrArg norm (eval₂_reverse_mul_pow (starRingEnd ℂ) (conj z) p)
  rw [hz', norm_mul, norm_pow, Complex.norm_conj, hz, one_pow, mul_one, eval₂_at_apply,
    Complex.norm_conj] at e
  rwa [turn, eval_map]

lemma turn_mahler (p : ℂ[X]) : (turn p).mahlerMeasure = p.mahlerMeasure := by
  by_cases hp : p = 0
  · simp [hp,turn]
  have ht : turn p ≠ 0 := fun h => turn_zero hp (by rw [h, coeff_zero])
  rw [mahlerMeasure_def_of_ne_zero hp, mahlerMeasure_def_of_ne_zero ht]
  congr 2
  apply intervalIntegral.integral_congr
  intro x _
  exact congrArg Real.log (turn_norm p (z := circleMap 0 1 x) (by simp [norm_circleMap_zero]))

lemma derivative_card {p : ℂ[X]} (hp : p.coeff 0 ≠ 0) :
    (derivative p).support.card < p.support.card := by
  refine lt_of_le_of_lt ?_ (Finset.card_erase_lt_of_mem (mem_support_iff.mpr hp))
  apply Finset.card_le_card_of_injOn (fun i => i + 1) _ (add_left_injective (1:ℕ)).injOn
  intro i hi
  rw [Finset.mem_coe, mem_support_iff, coeff_derivative] at hi
  exact Finset.mem_erase.mpr ⟨Nat.succ_ne_zero _, mem_support_iff.mpr (left_ne_zero_of_mul hi)⟩

lemma upper_half {n : ℕ}
    (ih : ∀ u : ℂ[X], u.support.card ≤ n + 1 → ∀ j, ‖u.coeff j‖ ≤ 2 ^ n * u.mahlerMeasure)
    {p : ℂ[X]} (hc : p.support.card ≤ n + 2) (hp : p.coeff 0 ≠ 0)
    {i : ℕ} (hi : p.natDegree ≤ 2 * i) :
    ‖p.coeff i‖ ≤ 2 ^ (n+1) * p.mahlerMeasure := by
  have hm := mahlerMeasure_nonneg p
  have h2 : 1 ≤ (2:ℝ)^(n+1) := one_le_pow₀ (by norm_num)
  cases i with
  | zero =>
    have e : p.natDegree = 0 := by omega
    exact (by simpa only [leadingCoeff, e] using leadingCoeff_le_mahlerMeasure p :
      ‖p.coeff 0‖ ≤ p.mahlerMeasure).trans (le_mul_of_one_le_left hm h2)
  | succ i =>
    have hn := derivative_card hp
    have h := ih (derivative p) (by omega) i
    rw [coeff_derivative, norm_mul, ← Nat.cast_succ, Complex.norm_natCast] at h
    have hdeg : (p.natDegree : ℝ) ≤ 2 * (↑(i+1:ℕ) : ℝ) := by exact_mod_cast hi
    refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr (Nat.succ_pos i) : (0:ℝ) < ↑(i+1:ℕ))
    calc
      _ ≤ _ := h
      _ ≤ 2 ^ n * ((2 * (↑(i+1:ℕ):ℝ)) * p.mahlerMeasure) :=
        mul_le_mul_of_nonneg_left ((derivative_bound p).trans
          (mul_le_mul_of_nonneg_right hdeg hm)) (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- The exponential estimate needed for a logarithmic number of harmonics.
The bound depends on the support size, with no dependence on the degree. -/
theorem coeff_le (n : ℕ) (p : ℂ[X]) (hc : p.support.card ≤ n + 1) (i : ℕ) :
    ‖p.coeff i‖ ≤ 2 ^ n * p.mahlerMeasure := by
  induction n generalizing p i with
  | zero =>
    rw [pow_zero, one_mul]
    by_cases h : p.coeff i = 0
    · rw [h, norm_zero]; exact mahlerMeasure_nonneg p
    have hp : p ≠ 0 := fun he => h (by simp [he])
    have hi : i = p.natDegree := Finset.card_le_one.mp hc
      i (mem_support_iff.mpr h) p.natDegree (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hp))
    rw [hi]
    exact leadingCoeff_le_mahlerMeasure p
  | succ n ih =>
    by_cases h : p.coeff i = 0
    · rw [h, norm_zero]
      exact mul_nonneg (by positivity) (mahlerMeasure_nonneg _)
    have hp : p ≠ 0 := fun he => h (by simp [he])
    have he := turn_coeff (le_natDegree_of_ne_zero h)
    have hi : p.natDegree - i ≤ (turn p).natDegree :=
      le_natDegree_of_ne_zero (norm_pos_iff.mp (he.symm ▸ norm_pos_iff.mpr h))
    have ht := (turn_card p).trans hc
    rw [← he, ← turn_mahler p]
    by_cases d : (turn p).natDegree ≤ 2 * (p.natDegree - i)
    · exact upper_half ih ht (turn_zero hp) d
    rw [← turn_coeff hi, ← turn_mahler (turn p)]
    have hq : turn p ≠ 0 := fun e => turn_zero hp (by simp [e])
    have hdeg := reverse_natDegree_le (turn p)
    have hm : (turn (turn p)).natDegree ≤ (turn p).natDegree :=
      (natDegree_map_le).trans hdeg
    exact upper_half ih ((turn_card _).trans ht) (turn_zero hq) (by omega)

end KAM.Supplement.Mahler
