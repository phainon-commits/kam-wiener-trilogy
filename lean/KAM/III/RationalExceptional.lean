import KAM.III.RationalPartitionGroup
import KAM.III.LedgerRationalDiscards

noncomputable section
namespace KAM.III
open Set Finset Polynomial

def exceptionalSlowSites (p : ℝ[X]) (B : ℚ → ℝ) (t : ℝ) (Q : Finset ℚ)
    (boundary : Finset ℝ) (grid : ℤ → ℝ) (S : Finset ℤ) : Finset ℤ :=
  S.filter (fun i => grid i ∈ boundary ∪ Q.biUnion (fun q => rationalBandCuts p (B q) t))

theorem exceptionalSlowSites_card (p : ℝ[X]) (B : ℚ → ℝ) (t : ℝ) (Q : Finset ℚ)
    (boundary : Finset ℝ) (grid : ℤ → ℝ) (S : Finset ℤ) (hg : Function.Injective grid) :
    (exceptionalSlowSites p B t Q boundary grid S).card ≤
      boundary.card+Q.card*(2*p.natDegree) := by
  let E := exceptionalSlowSites p B t Q boundary grid S
  have hCover : E.image grid ⊆ boundary ∪ Q.biUnion (fun q => rationalBandCuts p (B q) t) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  have hN := Finset.card_le_card hCover
  have hEq := Finset.card_image_of_injective E hg
  rw [hEq] at hN
  refine hN.trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add_left (Finset.card_biUnion_le.trans ?_) _
  have H := Finset.sum_le_sum (s := Q) (g := fun _ => 2*p.natDegree)
      (fun q _ => rationalBandCuts_card p (B q) t)
  simpa [sum_const,nsmul_eq_mul] using H
theorem exceptionalSlowSites_normalized (p : ℝ[X]) (B : ℚ → ℝ) (t : ℝ) (Q : Finset ℚ)
    (boundary : Finset ℝ) (grid : ℤ → ℝ) (S : Finset ℤ) (hg : Function.Injective grid)
    {P U C n₀ : ℝ} (hP : 1 ≤ P) (hU : 0 < U) (hU' : P^(0.5:ℝ) ≤ 2*U)
    (hC : 0 ≤ C) (hn₀ : 0 ≤ n₀) (hn₀' : n₀ ≤ 0.083)
    (hQ : (Q.card:ℝ) ≤ C*P^n₀) (hPdeg : (p.natDegree:ℝ) ≤ P^(0.12:ℝ))
    (hB : (boundary.card:ℝ) ≤ C*P^(0.12:ℝ)) :
    ((exceptionalSlowSites p B t Q boundary grid S).card:ℝ)/U ≤
      6*C*P^(-(0.29:ℝ)) := by
  have hp := zero_lt_one.trans_le hP
  have hN : (((exceptionalSlowSites p B t Q boundary grid S).card:ℕ):ℝ) ≤
      boundary.card+(Q.card:ℝ)*(2*(p.natDegree:ℝ)) := by
    exact_mod_cast exceptionalSlowSites_card p B t Q boundary grid S hg
  have hBound : (boundary.card:ℝ)+(Q.card:ℝ)*(2*(p.natDegree:ℝ)) ≤ 3*C*P^(0.12+n₀) := by
    have h₁ : (boundary.card:ℝ) ≤ C*P^(0.12+n₀) :=
      hB.trans (mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) hC)
    have h₂ : (Q.card:ℝ)*(2*(p.natDegree:ℝ)) ≤ 2*C*P^(0.12+n₀) := by
      refine (mul_le_mul hQ (mul_le_mul_of_nonneg_left hPdeg (by norm_num)) (by positivity) (by positivity)).trans_eq ?_
      rw [Real.rpow_add hp]
      ring
    linarith
  have hInv : 1/U ≤ 2*P^(-(0.5:ℝ)) := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv]
    exact (div_le_div_iff₀ hU (pow_pos_of_large hP _)).2 (by simpa only [one_mul] using hU')
  calc
    _ ≤ (3*C*P^(0.12+n₀))/U := div_le_div_of_nonneg_right (hN.trans hBound) hU.le
    _ ≤ (3*C*P^(0.12+n₀))*(2*P^(-(0.5:ℝ))) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = 6*C*P^(0.12+n₀-0.5) := by
      rw [show (3*C*P^(0.12+n₀))*(2*P^(-(0.5:ℝ))) = 6*C*(P^(0.12+n₀)*P^(-(0.5:ℝ))) by ring,
        ← Real.rpow_add hp]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) (by positivity)

theorem exceptionalSlowSites_charge {νs : Finset ℕ} {D : ℕ} {E : Finset ℤ}
    {U : ℝ} (hU : 0 < U) (hD : 0 < D) (hν : νs.card ≤ D)
    (support : ℕ → Finset ℤ) (f : ℕ → ℤ → ℂ)
    (hs : ∀ ν ∈ νs, support ν ⊆ E)
    (hf : ∀ ν ∈ νs, ∀ i ∈ support ν, ‖f ν i‖ ≤ 1) :
    (∑ ν ∈ νs, ‖∑ i ∈ support ν, f ν i‖/U)/(D:ℝ) ≤ (E.card:ℝ)/U := by
  have hν' : (νs.card:ℝ) ≤ (D:ℝ) := Nat.cast_le.mpr hν
  have H (ν : ℕ) (hν : ν ∈ νs) : ‖∑ i ∈ support ν, f ν i‖/U ≤ (E.card:ℝ)/U := by
    have H₁ : ‖∑ i ∈ support ν, f ν i‖ ≤ ((support ν).card:ℝ) := by
      exact (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (hf ν hν))
    have H₂ : ((support ν).card:ℝ) ≤ E.card := Nat.cast_le.mpr (Finset.card_le_card (hs ν hν))
    exact div_le_div_of_nonneg_right (H₁.trans H₂) hU.le
  have hD₀ : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  refine (div_le_div_of_nonneg_right (sum_le_sum (s := νs) H) hD₀.le).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hν' (by positivity)) hD₀.le).trans_eq
    (by rw [mul_comm (D:ℝ),mul_div_cancel_right₀ _ hD₀.ne'])

end KAM.III