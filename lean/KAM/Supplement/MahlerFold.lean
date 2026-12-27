import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Reflecting exterior roots across the unit circle increases the modulus
of the derivative on the circle away from the zeros. -/
noncomputable section
open Polynomial ComplexConjugate
open scoped Polynomial
namespace KAM.Supplement.Mahler

def slope (p : ℂ[X]) (z : ℂ) : ℂ := z * (derivative p).eval z / p.eval z

structure Folds (p q : ℂ[X]) : Prop where
  ne : q ≠ 0
  deg : q.natDegree = p.natDegree
  inner : ∀ z : ℂ, 1 < ‖z‖ → q.eval z ≠ 0
  norm : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ = ‖p.eval z‖
  compare : ∀ z : ℂ, ‖z‖ = 1 → p.eval z ≠ 0 →
    |(slope p z).re| ≤ (slope q z).re ∧ (slope p z).im = (slope q z).im

theorem Folds.eval_ne {p q : ℂ[X]} (h : Folds p q) {z : ℂ} (hz : ‖z‖ = 1)
    (hp : p.eval z ≠ 0) : q.eval z ≠ 0 := by
  rw [← norm_pos_iff, h.norm z hz]
  exact norm_pos_iff.mpr hp

theorem slope_mul {p q : ℂ[X]} {z : ℂ} (hp : p.eval z ≠ 0) (hq : q.eval z ≠ 0) :
    slope (p * q) z = slope p z + slope q z := by
  simp only [slope, derivative_mul, eval_add, eval_mul]
  field_simp

theorem Folds.mul {p q u v : ℂ[X]} (h : Folds p q) (g : Folds u v) (hp : p ≠ 0)
    (hu : u ≠ 0) : Folds (p * u) (q * v) where
  ne := mul_ne_zero h.ne g.ne
  deg := by rw [natDegree_mul h.ne g.ne, natDegree_mul hp hu, h.deg, g.deg]
  inner z hz := by rw [eval_mul]; exact mul_ne_zero (h.inner z hz) (g.inner z hz)
  norm z hz := by rw [eval_mul, eval_mul, norm_mul, norm_mul, h.norm z hz, g.norm z hz]
  compare z hz hpu := by
    rw [eval_mul, mul_ne_zero_iff] at hpu
    obtain ⟨a,b⟩ := hpu
    obtain ⟨a₁,a₂⟩ := h.compare z hz a
    obtain ⟨b₁,b₂⟩ := g.compare z hz b
    rw [slope_mul a b, slope_mul (h.eval_ne hz a) (g.eval_ne hz b)]
    simp only [Complex.add_re, Complex.add_im, a₂, b₂, and_true]
    exact (abs_add_le _ _).trans (add_le_add a₁ b₁)

theorem folds_C {c : ℂ} (hc : c ≠ 0) : Folds (C c) (C c) where
  ne := C_ne_zero.mpr hc
  deg := rfl
  inner _ _ := by simpa
  norm _ _ := rfl
  compare _ _ _ := by simp [slope]

lemma slope_half (w : ℂ) : ‖w - 1‖ ≤ ‖w‖ ↔ 1 / 2 ≤ w.re := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, sub_zero]
  constructor <;> intro h <;> nlinarith

lemma slope_linear {z a : ℂ} (hz : ‖z‖ = 1) (hne : z - a ≠ 0) :
    1 / 2 ≤ (z / (z - a)).re ↔ ‖a‖ ≤ 1 := by
  rw [← slope_half, div_sub_one hne, sub_sub_cancel, norm_div, norm_div, hz]
  exact div_le_div_iff_of_pos_right (norm_pos_iff.mpr hne)

lemma folds_atom (a : ℂ) : ∃ q : ℂ[X], Folds (X - C a) q := by
  by_cases ha : ‖a‖ ≤ 1
  · refine ⟨X - C a, X_sub_C_ne_zero a, rfl, ?_, fun _ _ => rfl, ?_⟩
    · intro z hz
      simp only [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr (fun e => hz.not_ge (by rwa [e]))
    · intro z hz hn
      simp only [eval_sub, eval_X, eval_C] at hn
      simp only [slope, derivative_X_sub_C, eval_one, mul_one, eval_sub, eval_X, eval_C,
        and_true]
      exact le_of_eq (abs_of_nonneg (le_trans (by norm_num) ((slope_linear hz hn).mpr ha)))
  have hgt : 1 < ‖a‖ := lt_of_not_ge ha
  have hna : conj a ≠ 0 := norm_pos_iff.mp (by rw [Complex.norm_conj]; linarith)
  let q : ℂ[X] := C (conj a) * (X - C (conj a)⁻¹)
  have hq (z : ℂ) : q.eval z = conj a * z - 1 := by
    simp only [q, eval_mul, eval_C, eval_sub, eval_X, mul_sub, mul_inv_cancel₀ hna]
  have hu {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hz, one_pow, Complex.ofReal_one]
  have he {z : ℂ} (hz : ‖z‖ = 1) : q.eval z = -(z * conj (z - a)) := by
    rw [hq, map_sub, mul_sub, hu hz]
    ring
  refine ⟨q, mul_ne_zero (C_ne_zero.mpr hna) (X_sub_C_ne_zero _), ?_, ?_, ?_, ?_⟩
  · unfold q
    rw [natDegree_C_mul hna, natDegree_X_sub_C, natDegree_X_sub_C]
  · intro z hz
    rw [hq, sub_ne_zero]
    intro e
    have h := one_lt_mul_of_lt_of_le hgt hz.le
    rw [← Complex.norm_conj a, ← norm_mul, e, norm_one] at h
    exact h.false
  · intro z hz
    rw [he hz, norm_neg, norm_mul, hz, one_mul, Complex.norm_conj, eval_sub, eval_X, eval_C]
  · intro z hz hn
    simp only [eval_sub, eval_X, eval_C] at hn
    have hs : slope q z = 1 - conj (z / (z - a)) := by
      have h1 : conj z - conj a ≠ 0 := by rw [← map_sub, ← norm_pos_iff, Complex.norm_conj]; exact norm_pos_iff.mpr hn
      have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact one_pos)
      have hd : derivative q = C (conj a) := by simp [q, derivative_mul]
      rw [slope, hd, eval_C, he hz, map_div₀, map_sub]
      field_simp
      ring
    have h := not_le.mp (mt (slope_linear hz hn).mp ha)
    rw [hs]
    simp only [slope, derivative_X_sub_C, eval_one, mul_one, eval_sub, eval_X, eval_C,
      Complex.sub_re, Complex.one_re, Complex.conj_re, Complex.sub_im, Complex.one_im,
      Complex.conj_im, zero_sub, neg_neg, and_true, abs_le]
    constructor <;> linarith

end KAM.Supplement.Mahler
