import KAM.III.RationalPartDisjoint
import KAM.III.CellCover
import KAM.III.RationalGlobalCost

noncomputable section
namespace KAM.III
open Finset

theorem rational_plan_pairs_total {ι : Type*} {P U ν : ℕ}
    (I : ι → Cells.Arc U) (cls : ℤ → Fin 8) (c : Fin 8) (i : ι) :
    ∑ b ∈ Cells.blocks P U, (Cells.pairs ((Cells.plan P I cls c) (i,b)).members ν).card ≤ U := by
  let S b := Cells.pairs ((Cells.plan P I cls c) (i,b)).members ν
  have hS b : S b ⊆ Cells.portion P U b := by
    intro n hn
    exact (mem_filter.mp (mem_filter.mp hn).1).1
  exact rational_sum_block_card _ S U
    (fun b _ => (hS b).trans (Cells.portion_subset P U b))
    (fun b _ k _ h => (Cells.portion_disjoint (P:=P) (U:=U) h).mono (hS b) (hS k))

theorem rational_plan_sum_charge {ι : Type*} {P U ν : ℕ} {C w H : ℝ}
    (T : Finset ι) (I : ι → Cells.Arc U) (cls : ℤ → Fin 8) (c : Fin 8)
    (hU : 0 < U) (hH : 0 ≤ H) (f : (ι×ℕ) → ℤ → ℤ → ℝ)
    (h : ∀ b ∈ Cells.layout P U T, ∀ j ∈ Cells.nearby P U ν C w,
      ∀ n ∈ Cells.pairs ((Cells.plan P I cls c) b).members ν, f b j n ≤ H/(U:ℝ)) :
    (∑ b ∈ Cells.layout P U T, ∑ j ∈ Cells.nearby P U ν C w,
      ∑ n ∈ Cells.pairs ((Cells.plan P I cls c) b).members ν, f b j n) ≤
      (T.card:ℝ)*((Cells.nearby P U ν C w).card:ℝ)*H := by
  classical
  let J := Cells.plan P I cls c
  let V := Cells.nearby P U ν C w
  have hRow (i : ι) (hi : i∈T) (j : ℤ) (hj : j∈V) :
      ∑ b ∈ Cells.blocks P U, ∑ n ∈ Cells.pairs (J (i,b)).members ν, f (i,b) j n ≤ H := by
    refine (sum_le_sum (fun b hb => sum_le_sum (fun n hn => h (i,b) (mem_product.mpr ⟨hi,hb⟩)
      j hj n hn))).trans ?_
    simp only [sum_const,nsmul_eq_mul,← sum_mul]
    have hN : ∑ b ∈ Cells.blocks P U, ((Cells.pairs (J (i,b)).members ν).card:ℝ) ≤ U := by
      exact_mod_cast rational_plan_pairs_total (ν:=ν) I cls c i
    exact (mul_le_mul_of_nonneg_right hN (by positivity)).trans_eq
      (by field_simp [show (U:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hU.ne'])
  rw [Cells.layout,sum_product]
  refine (sum_le_sum (g := fun _ => (V.card:ℝ)*H) (fun i hi => ?_)).trans_eq ?_
  · rw [sum_comm]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=V) (g:=fun _ => H) (hRow i hi)
  · simp [V,mul_assoc]

end KAM.III
