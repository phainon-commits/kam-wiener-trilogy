import KAM.III.LedgerRationalBands

noncomputable section
namespace KAM.III
open Finset

theorem rational_dyadic_count {P A B : ℝ} (hP : 1 ≤ P) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (S : Finset ℤ) (hS : ∀ k ∈ S, ∃ x ∈ Set.Icc (P^(-A)) (P^B), k=⌊Real.log x/Real.log 2⌋) :
    (S.card:ℝ) ≤ ((A+B)/Real.log 2+2)*(1+Real.log P) := by
  have hp := zero_lt_one.trans_le hP
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hlog := Real.log_nonneg hP
  have hK (k : ℤ) (hk : k ∈ S) :
      (-A)*Real.log P/Real.log 2-1 ≤ k ∧ (k:ℝ) ≤ B*Real.log P/Real.log 2 := by
    obtain ⟨x,hx,he⟩ := hS k hk
    have hx₀ : 0 < x := (Real.rpow_pos_of_pos hp (-A)).trans_le hx.1
    have hLower := Real.log_le_log (Real.rpow_pos_of_pos hp (-A)) hx.1
    have hUpper := Real.log_le_log hx₀ hx.2
    rw [Real.log_rpow hp] at hLower hUpper
    have h₁ := div_le_div_of_nonneg_right hLower h₂.le
    have h₂' := div_le_div_of_nonneg_right hUpper h₂.le
    have H₀ := Int.floor_le (Real.log x/Real.log 2)
    have H₁ := Int.lt_floor_add_one (Real.log x/Real.log 2)
    rw [← he] at H₀ H₁
    exact ⟨by linarith only [H₁,h₁],H₀.trans h₂'⟩
  let E := (A+B)*Real.log P/Real.log 2+1
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have H := integer_grid_card (s := S) hE (fun i hi j hj => ?_)
  · refine H.trans ?_
    dsimp [E]
    have H₀ : 0 ≤ (A+B)/Real.log 2 := by positivity
    nlinarith only [H₀,hlog,show (A+B)*Real.log P/Real.log 2 =
      ((A+B)/Real.log 2)*Real.log P by ring]
  · refine abs_le.mpr ⟨?_,?_⟩
    · dsimp [E]
      linarith only [(hK i hi).1,(hK j hj).2,
        show (A+B)*Real.log P/Real.log 2 = (A*Real.log P)/Real.log 2+
          (B*Real.log P)/Real.log 2 by ring,
        show -A*Real.log P/Real.log 2 = -(A*Real.log P/Real.log 2) by ring]
    · dsimp [E]
      linarith only [(hK i hi).2,(hK j hj).1,
        show (A+B)*Real.log P/Real.log 2 = (A*Real.log P)/Real.log 2+
          (B*Real.log P)/Real.log 2 by ring,
        show -A*Real.log P/Real.log 2 = -(A*Real.log P/Real.log 2) by ring]

theorem rational_dyadic_pair_count {P C₁ C₂ : ℝ} {S : Finset (ℤ×ℤ)}
    (hP : 1 ≤ P) (hC₁ : 0 ≤ C₁)
    (h₁ : ((S.image Prod.fst).card:ℝ) ≤ C₁*(1+Real.log P))
    (h₂ : ((S.image Prod.snd).card:ℝ) ≤ C₂*(1+Real.log P)) :
    (S.card:ℝ) ≤ (C₁*C₂)*(1+Real.log P)^2 := by
  have hlog := Real.log_nonneg hP
  have hSub : S ⊆ (S.image Prod.fst) ×ˢ (S.image Prod.snd) := fun q hq =>
    mem_product.mpr ⟨mem_image_of_mem _ hq,mem_image_of_mem _ hq⟩
  have H := Finset.card_le_card hSub
  rw [Finset.card_product] at H
  have H' : (S.card:ℝ) ≤ ((S.image Prod.fst).card:ℝ)*((S.image Prod.snd).card:ℝ) :=
    by exact_mod_cast H
  exact H'.trans ((mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring))

end KAM.III
