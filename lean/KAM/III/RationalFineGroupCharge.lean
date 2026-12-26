import KAM.III.RationalPlanCharge
import KAM.III.RationalFineCharge

noncomputable section
namespace KAM.III
open Classical Finset

theorem rational_fine_group_patch_charge {ι : Type*} {P U ν : ℕ} {A B M : ℝ}
    (T : Finset ι) (I : ι → Cells.Arc U) (cls : ℤ → Fin 8) (c : Fin 8)
    (J : Finset ℤ) (K : Finset ℕ) (k : Ledger.Point) (hk : Ledger.Domain k)
    (hP : 1 ≤ (P:ℝ)) (hU : 0 < U) (_hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hArc : (T.card:ℝ) ≤ A*(P:ℝ)^(0.00193:ℝ))
    (hCount : (K.card:ℝ) ≤ M*(P:ℝ)^(k.grid/100000))
    (f : ι → ℕ → ℤ → ℤ → ℕ → ℂ)
    (hF : ∀ i∈T, ∀ b n, ∀ j∈J, ∀ p∈K, ‖f i b j n p‖ ≤ B*(P:ℝ)^(k.betaExp-k.loExp)/(U:ℝ))
    (hOne : ∀ i∈T, ∀ b n p, ∀ j ∈ J, ∀ l ∈ J, f i b j n p ≠ 0 → f i b l n p ≠ 0 → j=l) :
    (∑ b ∈ Cells.layout P U T,
      ‖∑ j ∈ J, ∑ n ∈ Cells.pairs ((Cells.plan P I cls c) b).members ν, ∑ p ∈ K,
        f b.1 b.2 j n p‖) ≤ A*(M*B)*(P:ℝ)^(-k.wExp-0.00027) := by
  let X i b := Cells.pairs ((Cells.plan P I cls c) (i,b)).members ν
  let G i b := ‖∑ j ∈ J, ∑ n ∈ X i b, ∑ p ∈ K, f i b j n p‖
  let R := B*(P:ℝ)^(k.betaExp-k.loExp)/(U:ℝ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hX i (hi : i∈T) b : G i b ≤ ((X i b).card:ℝ)*((K.card:ℝ)*R) := by
    unfold G
    rw [sum_comm (s:=J)]
    refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => (K.card:ℝ)*R) (fun n (_ : n∈X i b) => ?_)).trans_eq ?_)
    · refine (norm_sum_le ..).trans ?_
      exact (rational_fine_patch_sum J K (fun j p => f i b j n p) (fun _ => R)
        (fun _ _ => hR) (fun j hj p hp => hF i hi b n j hj p hp) (fun p _ j hj l hl => hOne i hi b n p j hj l hl)).trans_eq
        (by simp only [sum_const,nsmul_eq_mul])
    · simp only [sum_const,nsmul_eq_mul]
  rw [Cells.layout,sum_product]
  change (∑ i ∈ T, ∑ b ∈ Cells.blocks P U, G i b) ≤ _
  refine rational_fine_arc_charge hP hk T (mul_nonneg hM hB) hArc _ ?_
  intro i hi
  refine (sum_le_sum (fun b (_ : b∈Cells.blocks P U) => hX i hi b)).trans ?_
  rw [← sum_mul]
  have hN : ∑ b ∈ Cells.blocks P U, ((X i b).card:ℝ) ≤ U := by
    exact_mod_cast rational_plan_pairs_total (ν:=ν) I cls c i
  refine (mul_le_mul_of_nonneg_right hN (by positivity)).trans ?_
  dsimp only [R]
  rw [show (U:ℝ)*((K.card:ℝ)*(B*(P:ℝ)^(k.betaExp-k.loExp)/U)) =
    ((K.card:ℝ)*B)*(P:ℝ)^(k.betaExp-k.loExp) by
      field_simp [Nat.cast_ne_zero.mpr hU.ne']]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCount hB) (by positivity)).trans_eq ?_
  rw [show ((M*(P:ℝ)^(k.grid/100000))*B)*(P:ℝ)^(k.betaExp-k.loExp) =
    (M*B)*((P:ℝ)^(k.grid/100000)*(P:ℝ)^(k.betaExp-k.loExp)) by ring,
    ← Real.rpow_add (zero_lt_one.trans_le hP),
    show k.grid/100000+(k.betaExp-k.loExp)=k.betaExp+k.grid/100000-k.loExp by ring]

end KAM.III
