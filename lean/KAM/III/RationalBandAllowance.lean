import KAM.III.RationalBandPartition
import KAM.III.LedgerRationalCenter

noncomputable section
namespace KAM.III
open Finset Polynomial Set

theorem rationalBandPartition_count_power {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ} {Q : Finset ℚ}
    {boundary : Finset ℝ} {grid : ℤ → ℝ} {l r : ℤ}
    (part : RationalBandPartition p B t Q boundary grid l r)
    {P n₀ C : ℝ} (hP : 1 ≤ P) (hC : 0 ≤ C)
    (hQ : (Q.card:ℝ) ≤ C*P^n₀) (hp : (p.natDegree:ℝ) ≤ P^(0.120:ℝ))
    (hBoundary : (boundary.card:ℝ) ≤ C*P^(0.120:ℝ)) :
    (part.parts.card:ℝ) ≤ C*(C+3)*P^(0.1205+n₀) := by
  have hpos := zero_lt_one.trans_le hP
  have hP₀ : 1 ≤ P^(0.120:ℝ) := Real.one_le_rpow hP (by norm_num)
  have H : (part.parts.card:ℝ) ≤ (Q.card:ℝ)*(2*(p.natDegree:ℝ)+boundary.card+1) := by
    exact_mod_cast part.count
  have H' : 2*(p.natDegree:ℝ)+boundary.card+1 ≤ (C+3)*P^(0.120:ℝ) := by
    linarith only [hp,hBoundary,hP₀]
  refine H.trans ((mul_le_mul hQ H' (by positivity) (by positivity)).trans ?_)
  rw [show (C*P^n₀)*((C+3)*P^(0.120:ℝ)) =
    C*(C+3)*(P^n₀*P^(0.120:ℝ)) by ring,← Real.rpow_add hpos]
  exact mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) (by positivity)

theorem rationalBandPartition_allowance {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ} {Q : Finset ℚ}
    {boundary : Finset ℝ} {grid : ℤ → ℝ} {l r : ℤ}
    (part : RationalBandPartition p B t Q boundary grid l r) (hg : StrictMono grid)
    (h₀ : 0 ≤ grid l) (h₁ : grid r ≤ 1)
    {P n₀ C : ℝ} (hP : 1 ≤ P) (hC : 0 ≤ C)
    (hQ : (Q.card:ℝ) ≤ C*P^n₀) (hp : (p.natDegree:ℝ) ≤ P^(0.120:ℝ))
    (hBoundary : (boundary.card:ℝ) ≤ C*P^(0.120:ℝ)) :
    ∑ q ∈ Q, rationalAllowance part.parts Prod.fst
      (fun i => grid (part.lo i)) (fun i => grid (part.hi i)) P (0.1205+n₀) q ≤ 1+C*(C+3) := by
  have hN := rationalBandPartition_count_power part hP hC hQ hp hBoundary
  have hMaps (i : ℚ×ℕ) (hi : i ∈ part.parts) : i.1 ∈ Q := part.labels i hi
  have hLen := rational_ordered_length part.parts (fun i => grid (part.lo i))
    (fun i => grid (part.hi i)) (r := 1) (l := 0) zero_le_one
    (fun i hi => h₀.trans (hg.monotone (part.ends i hi).1))
    (fun i hi => hg.monotone (part.ends i hi).2.1)
    (fun i hi => (hg.monotone (part.ends i hi).2.2).trans h₁)
    (fun i hi j hj hn => (part.disjoint i hi j hj hn).imp (fun h => (hg h).le) (fun h => (hg h).le))
  unfold rationalAllowance
  rw [sum_fiberwise_of_maps_to hMaps,sum_add_distrib,sum_const,nsmul_eq_mul]
  have hδ : P^(0.1205+n₀)*P^(-(0.1205+n₀))=1 := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hP),add_neg_cancel,Real.rpow_zero]
  have hCoeff : (part.parts.card:ℝ)*P^(-(0.1205+n₀)) ≤ C*(C+3) := by
    refine (mul_le_mul_of_nonneg_right hN (by positivity)).trans_eq ?_
    rw [mul_assoc,hδ,mul_one]
  linarith

end KAM.III
