import KAM.III.RationalBandAllowance
import KAM.III.RationalPointwise

noncomputable section
namespace KAM.III
open Set Finset Polynomial

theorem rational_partition_group {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ} {Q : Finset ℚ}
    {boundary : Finset ℝ} {grid : ℤ → ℝ} {l r : ℤ}
    (part : RationalBandPartition p B t Q boundary grid l r) (hg : StrictMono grid)
    (h₀ : 0 ≤ grid l) (h₁ : grid r ≤ 1)
    {P n₀ C₀ C w γ : ℝ} {D : ℕ} {S : Finset (ℕ×ℚ)}
    (hP : 1 ≤ P) (hD : 0 < D) (hC₀ : 0 ≤ C₀) (hC : 1 ≤ C)
    (hCN : C₀*(C₀+3) ≤ C-1)
    (hQ : (Q.card:ℝ) ≤ C₀*P^n₀) (hp : (p.natDegree:ℝ) ≤ P^(0.120:ℝ))
    (hBoundary : (boundary.card:ℝ) ≤ C₀*P^(0.120:ℝ))
    (hν : ∀ v ∈ S, 1 ≤ v.1 ∧ v.1 ≤ D ∧ v.2.den ∣ v.1)
    (hDen : ∀ v ∈ S, P^γ/C ≤ (v.2.den:ℝ))
    (hLabels : ∀ v ∈ S, v.2 ∈ part.parts.image Prod.fst)
    (F : ℕ → ℚ×ℕ → ℂ) (cost : ℕ×ℚ → ℝ)
    (hCost : ∀ v ∈ S, cost v ≤ ∑ i ∈ part.parts.filter (fun i => i.1=v.2), ‖F v.1 i‖)
    (hOne : ∀ v ∈ S, ∀ i ∈ part.parts, i.1=v.2 →
      ‖F v.1 i‖ ≤ C*P^(-(w-γ+0.0002))*(grid (part.hi i)-grid (part.lo i)+P^(-(0.1205+n₀)))) :
    (∑ v ∈ S, cost v)/(D:ℝ) ≤ C^3*P^(-w-0.0002) := by
  have hN := (rationalBandPartition_count_power part hP hC₀ hQ hp hBoundary).trans
    (mul_le_mul_of_nonneg_right hCN (pow_pos_of_large hP _).le)
  exact signed_paired_group_average Prod.fst (fun i => grid (part.lo i)) (fun i => grid (part.hi i))
    F cost hP hD hC
    (fun i hi => h₀.trans (hg.monotone (part.ends i hi).1))
    (fun i hi => hg.monotone (part.ends i hi).2.1)
    (fun i hi => (hg.monotone (part.ends i hi).2.2).trans h₁)
    (fun i hi k hk hne => (part.disjoint i hi k hk hne).imp (fun h => (hg h).le) (fun h => (hg h).le))
    hN hν hDen hLabels hCost hOne

end KAM.III
