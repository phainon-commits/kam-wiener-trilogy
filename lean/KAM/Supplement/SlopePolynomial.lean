import KAM.Supplement.MahlerSparse
import KAM.Supplement.Defs

/-! Passing from a sparse real Fourier series to the logarithmic mean. -/
noncomputable section
namespace KAM.Supplement
open KAM.I.Strip MeasureTheory Real
open scoped Polynomial

structure SparseSlope (m D : ℕ) (p : KAM.I.Strip.Seq) : Prop where
  real : RealSeq p
  zero : p 0 = 0
  cutoff : ∀ i : ℤ, D < i.natAbs → p i = 0
  terms : ∃ S : Finset ℤ, S.card ≤ 2 * m ∧ ∀ i : ℤ, p i ≠ 0 → i ∈ S
  lower : 1 / 2 ≤ ∑' i : ℤ, ‖p i‖
  upper : ∑' i : ℤ, ‖p i‖ ≤ 1

namespace SparseSlope
variable {m D : ℕ} {p : KAM.I.Strip.Seq}

theorem exact_terms (h : SparseSlope m D p) :
    ∃ S : Finset ℤ, S.card ≤ 2 * m ∧ ∀ i : ℤ, i ∈ S ↔ p i ≠ 0 := by
  obtain ⟨T,ht,hT⟩ := h.terms
  refine ⟨T.filter (fun i => p i ≠ 0), (Finset.card_filter_le _ _).trans ht, fun i => ?_⟩
  rw [Finset.mem_filter]
  exact ⟨And.right, fun hi => ⟨hT i hi,hi⟩⟩

theorem sizeable (h : SparseSlope m D p) :
    0 < m ∧ ∃ k : ℤ, p k ≠ 0 ∧ 1 ≤ (4 * m : ℝ) * ‖p k‖ := by
  obtain ⟨S,hs,hS⟩ := h.exact_terms
  have ht := h.lower
  rw [tsum_eq_sum (s := S) (fun i hi => by simp [not_not.mp (mt (hS i).mpr hi)])] at ht
  have hn : S.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at ht
    norm_num at ht
  have := Finset.card_pos.mpr hn
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image S (fun i => ‖p i‖) hn
  refine ⟨by omega,k,(hS k).mp hk,?_⟩
  have h' := ht.trans (Finset.sum_le_card_nsmul S _ _ hmax)
  rw [nsmul_eq_mul] at h'
  have hh := mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ 2 * m by exact_mod_cast hs)
    (norm_nonneg (p k))
  linarith

def pos (D : ℕ) (i : ℤ) := (i + D).toNat

def poly (S : Finset ℤ) (D : ℕ) (p : KAM.I.Strip.Seq) (ξ : ℝ) : ℂ[X] :=
  (∑ i ∈ S, Polynomial.monomial (pos D i) (p i)) - Polynomial.monomial D (ξ : ℂ)

lemma poly_card (S : Finset ℤ) (D : ℕ) (p : KAM.I.Strip.Seq) (ξ : ℝ) :
    (poly S D p ξ).support.card ≤ S.card + 1 := by
  refine le_trans (Finset.card_le_card (t := insert D (S.image (pos D))) ?_)
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
  intro j hj
  contrapose! hj
  rw [Finset.mem_insert, Finset.mem_image, not_or] at hj
  rw [Polynomial.mem_support_iff, not_not, poly, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, if_neg (Ne.symm hj.1), sub_zero]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Polynomial.coeff_monomial, if_neg (fun e => hj.2 ⟨i,hi,e⟩)]

lemma poly_coeff (h : SparseSlope m D p) {S : Finset ℤ} (hS : ∀ i : ℤ, i ∈ S ↔ p i ≠ 0)
    {k : ℤ} (hk : p k ≠ 0) (ξ : ℝ) : (poly S D p ξ).coeff (pos D k) = p k := by
  have hdk : k.natAbs ≤ D := le_of_not_gt (mt (h.cutoff k) hk)
  have hk0 : k ≠ 0 := by rintro rfl; exact hk h.zero
  have hne : D ≠ pos D k := by unfold pos; omega
  rw [poly, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    if_neg hne, sub_zero, Finset.sum_eq_single_of_mem k ((hS k).mpr hk)]
  · simp
  · intro i hi hik
    have hi' : i.natAbs ≤ D := le_of_not_gt (mt (h.cutoff i) ((hS i).mp hi))
    rw [Polynomial.coeff_monomial, if_neg (by unfold pos; omega)]

lemma circle_nat (x : ℝ) (n : ℕ) :
    circleMap 0 1 (2 * π * x) ^ n = wave (n : ℤ) x := by
  rw [circleMap_zero, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul, wave, mode]
  push_cast
  ring_nf

lemma poly_eval (h : SparseSlope m D p) {S : Finset ℤ} (hS : ∀ i : ℤ, i ∈ S ↔ p i ≠ 0)
    (ξ x : ℝ) : ‖(poly S D p ξ).eval (circleMap 0 1 (2 * π * x))‖ = ‖eval p x - (ξ : ℂ)‖ := by
  have ht : eval p x = ∑ i ∈ S, p i * wave i x := by
    refine tsum_eq_sum ?_
    intro i hi
    rw [not_not.mp (mt (hS i).mpr hi), zero_mul]
  have he : (poly S D p ξ).eval (circleMap 0 1 (2 * π * x)) =
      (eval p x - ξ) * wave D x := by
    rw [poly, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_monomial, circle_nat,
      ht, sub_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i.natAbs ≤ D := le_of_not_gt (mt (h.cutoff i) ((hS i).mp hi))
    rw [Polynomial.eval_monomial, circle_nat, show (pos D i : ℤ) = i + D by unfold pos; omega,
      wave_add, mul_assoc]
  rw [he, norm_mul, wave_real, mul_one]

theorem polynomial_witness (h : SparseSlope m D p) (ξ : ℝ) :
    ∃ q : ℂ[X], q ≠ 0 ∧ 1 ≤ 4 * (m:ℝ) * (2:ℝ) ^ (2*m) * q.mahlerMeasure ∧
    ∀ x : ℝ, ‖q.eval (circleMap 0 1 (2 * π * x))‖ = ‖eval p x - (ξ : ℂ)‖ := by
  obtain ⟨S,hs,hS⟩ := h.exact_terms
  obtain ⟨_,k,hk,hb⟩ := h.sizeable
  refine ⟨poly S D p ξ, ?_, ?_, h.poly_eval hS ξ⟩
  · intro e
    exact hk (by rw [← h.poly_coeff hS hk ξ, e, Polynomial.coeff_zero])
  · have he := Mahler.coeff_le (2*m) (poly S D p ξ)
      ((poly_card ..).trans (Nat.add_le_add_right hs 1)) (pos D k)
    rw [h.poly_coeff hS hk] at he
    rw [mul_assoc (4 * _)]
    exact hb.trans (mul_le_mul_of_nonneg_left he (by positivity))

end SparseSlope
end KAM.Supplement
