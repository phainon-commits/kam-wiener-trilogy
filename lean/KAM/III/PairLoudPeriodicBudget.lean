import KAM.III.PairLoudFixedBudget
import KAM.III.PairLoudExactProfiles

noncomputable section
namespace KAM.III.History.Loud
open Set Finset

section
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem periodic_iterated_budget {d n : ℕ} {f : E × (Fin d → ℝ) → G} {S : Set E}
    (hS : IsCompact S) (hf : ContDiff ℝ n f)
    (hper : ∀ a ∈ S, ∀ x : Fin d → ℝ, ∀ k : Fin d → ℤ,
      f (a,x+(fun i => (k i:ℝ)))=f (a,x)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ a ∈ S, IteratedBudget n B (fun x => f (a,x)) := by
  let K : Set (Fin d → ℝ) := { x | ∀ i, x i ∈ Icc (0:ℝ) 1 }
  have hK : IsCompact K := isCompact_pi_infinite fun _ => isCompact_Icc
  let V (z : E × (Fin d → ℝ)) := ∑ i ∈ range (n+1), ‖iteratedFDeriv ℝ i f z‖
  have hV : Continuous V := by
    unfold V
    exact continuous_finsetSum _ (fun i hi =>
      (hf.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi))).norm)
  obtain ⟨B,hB⟩ := (hS.prod hK).exists_bound_of_continuousOn hV.continuousOn
  refine ⟨max 1 B,le_max_left _ _,fun a ha => ⟨hf.comp (contDiff_const.prodMk contDiff_id),?_⟩⟩
  intro j hj x
  let y : Fin d → ℝ := fun q => Int.fract (x q)
  let k : Fin d → ℤ := fun q => ⌊x q⌋
  have hy : y ∈ K := fun q => ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hx : x=y+(fun q => (k q:ℝ)) := by
    funext q
    change x q = x q - (⌊x q⌋:ℤ) + (⌊x q⌋:ℤ)
    exact (sub_add_cancel _ _).symm
  have hper' := iterated_periodic_add (f:=fun u => f (a,u))
    (v:=fun q => (k q:ℝ)) (fun z => hper a ha z k) j y
  calc
    _ = ‖iteratedFDeriv ℝ j (fun z => f (a,z)) y‖ := by rw [← hper',← hx]
    _ ≤ ‖iteratedFDeriv ℝ j f (a,y)‖ := iterated_slice_bound hf hj a y
    _ ≤ V (a,y) := by
      unfold V
      exact single_le_sum (f:=fun j => ‖iteratedFDeriv ℝ j f (a,y)‖)
        (fun _ _ => norm_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hj))
    _ = ‖V (a,y)‖ := (Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)).symm
    _ ≤ B := hB _ ⟨ha,hy⟩
    _ ≤ max 1 B := le_max_right _ _

end

/-- Coordinate projection spends no additional derivative constant. -/
theorem IteratedBudget.coord {n d : ℕ} {B : ℝ} {f : ℝ → ℝ}
    (hf : IteratedBudget n B f) (i : Fin d) :
    IteratedBudget n B (fun x : Fin d → ℝ => f (x i)) := by
  let L : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    rw [one_mul]; exact norm_le_pi_norm x i)
  refine ⟨hf.1.comp L.contDiff,fun j hj x => ?_⟩
  change ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ B
  rw [L.iteratedFDeriv_comp_right hf.1 x (by exact_mod_cast hj)]
  have h := (iteratedFDeriv ℝ j f (L x)).norm_compContinuousLinearMap_le (fun _ => L)
  have hp : (∏ _k : Fin j, ‖L‖) ≤ 1 := by
    simpa using (prod_le_prod (fun _ _ => norm_nonneg L) (fun _ _ => hL) :
      (∏ _k : Fin j, ‖L‖) ≤ ∏ _k : Fin j, (1:ℝ))
  exact h.trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans (hf.2 j hj (L x)))

end KAM.III.History.Loud
