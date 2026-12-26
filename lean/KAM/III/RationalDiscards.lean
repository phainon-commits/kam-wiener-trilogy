import KAM.III.LedgerRationalLambda
import KAM.III.RationalLabels

noncomputable section
namespace KAM.III
open Finset

theorem rational_short_lag_count {S : Finset ℕ} {D : ℕ} {P d w : ℝ}
    (hP : 1 ≤ P) (hD : 0 < D) (hD' : P^d/2 ≤ (D:ℝ))
    (hS : ∀ ν ∈ S, 1 ≤ ν ∧ (ν:ℝ) ≤ P^(d-w-0.00020)) :
    (S.card:ℝ)/(D:ℝ) ≤ 2*P^(-w-0.00020) := by
  have hp := zero_lt_one.trans_le hP
  have hD₀ : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hSub : S ⊆ Finset.Icc 1 ⌊P^(d-w-0.00020)⌋₊ := by
    intro ν hv
    exact Finset.mem_Icc.mpr ⟨(hS ν hv).1,(Nat.le_floor_iff (by positivity)).2 (hS ν hv).2⟩
  have hN := Finset.card_le_card hSub
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hN
  have hA : (S.card:ℝ) ≤ P^(d-w-0.00020) :=
    (Nat.cast_le.mpr hN).trans (Nat.floor_le (by positivity))
  calc
    _ ≤ P^(d-w-0.00020)/(P^d/2) := div_le_div₀ (by positivity) hA (by positivity) hD'
    _ = _ := by
      rw [div_div_eq_mul_div,show P^(d-w-0.00020)*2=2*P^(d-w-0.00020) by ring,
        mul_div_assoc,← Real.rpow_sub hp,
        show d-w-0.00020-d = -w-0.00020 by ring]

theorem rational_boundary_points {S : Finset ℤ} (B : Finset ℝ) {U X T : ℝ}
    (hU : 0 < U) (hT : 0 ≤ T)
    (hS : ∀ n ∈ S, ∃ x ∈ B, |(n:ℝ)/U+X-x| ≤ T/U) :
    (S.card:ℝ) ≤ (B.card:ℝ)*(2*T+1) := by
  classical
  let C := fun x : ℝ => S.filter (fun n : ℤ => |(n:ℝ)/U+X-x| ≤ T/U)
  have hSub : S ⊆ B.biUnion C := by
    intro n hn
    obtain ⟨x,hx,h⟩ := hS n hn
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hn,h⟩⟩
  have hC (x : ℝ) : ((C x).card:ℝ) ≤ 2*T+1 := by
    refine integer_grid_card (D := 2*T) (by positivity) (fun i hi j hj => ?_)
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hj).2
    have H := (abs_sub ((i:ℝ)/U+X-x) ((j:ℝ)/U+X-x)).trans (add_le_add h₁ h₂)
    rw [show (i:ℝ)/U+X-x-((j:ℝ)/U+X-x)=((i:ℝ)-j)/U by ring,
      abs_div,abs_of_pos hU,← add_div,div_le_div_iff_of_pos_right hU] at H
    linarith
  have hN := (Finset.card_le_card hSub).trans (Finset.card_biUnion_le)
  have hR : (S.card:ℝ) ≤ ∑ x ∈ B, ((C x).card:ℝ) := by exact_mod_cast hN
  refine hR.trans ((sum_le_sum (s := B) (g := fun _ => 2*T+1) (fun x _ => hC x)).trans_eq ?_)
  simp only [sum_const,nsmul_eq_mul]
end KAM.III
