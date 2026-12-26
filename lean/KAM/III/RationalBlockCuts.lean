import KAM.III.CellPartition
import KAM.III.RationalSlowClass
import KAM.III.RationalBandPartition

noncomputable section
namespace KAM.III
open Set Finset Polynomial

def rationalBlockCuts (P U : ℕ) : Finset ℝ :=
  (insert ((Cells.blocks P U).card) (Cells.blocks P U)).image (fun b => (Cells.stop P U b:ℝ)/U)

def rationalPlanCuts (P U : ℕ) (p : ℝ[X]) : Finset ℝ :=
  rationalClassCuts p (slowThresholds P) ∪ rationalBlockCuts P U

theorem rational_blockCuts_mem (P U b : ℕ) (hb : b ∈ Cells.blocks P U) :
    (Cells.stop P U b:ℝ)/U ∈ rationalBlockCuts P U :=
  mem_image_of_mem _ (mem_insert_of_mem hb)

theorem rational_plan_block_const {P U : ℕ} (hU : 0 < (U:ℝ)) {n k : ℤ} {b d : ℕ}
    (hbn : n ∈ Cells.portion P U b) (hdk : k ∈ Cells.portion P U d)
    (hb : b ∈ Cells.blocks P U) (hd : d ∈ Cells.blocks P U)
    (h : ∀ x ∈ Icc (min ((n:ℝ)/U) ((k:ℝ)/U)) (max ((n:ℝ)/U) ((k:ℝ)/U)),
      x ∉ rationalBlockCuts P U) :
    b=d := by
  have hn := mem_Ico.mp hbn
  have hk := mem_Ico.mp hdk
  have H {j l : ℕ} {p q : ℤ}
      (hjl : j < l) (hp : p ∈ Cells.portion P U j) (hq : q ∈ Cells.portion P U l) :
      (Cells.stop P U l:ℤ) ∈ Set.Icc p q := by
    have hm := Cells.stop_monotone P U (show j+1 ≤ l from hjl)
    exact ⟨(mem_Ico.mp hp).2.le.trans (Int.ofNat_le.mpr hm),(mem_Ico.mp hq).1⟩
  rcases lt_trichotomy b d with hbd|hbd|hbd
  · exfalso
    have hd₀ := H hbd hbn hdk
    have hL := div_le_div_of_nonneg_right (show (n:ℝ) ≤ (Cells.stop P U d:ℝ) by exact_mod_cast hd₀.1) hU.le
    have hR := div_le_div_of_nonneg_right (show (Cells.stop P U d:ℝ) ≤ (k:ℝ) by exact_mod_cast hd₀.2) hU.le
    exact h _ ⟨(min_le_left _ _).trans hL,hR.trans (le_max_right _ _)⟩ (rational_blockCuts_mem P U d hd)
  · exact hbd
  · exfalso
    have hb₀ := H hbd hdk hbn
    have hL := div_le_div_of_nonneg_right (show (k:ℝ) ≤ (Cells.stop P U b:ℝ) by exact_mod_cast hb₀.1) hU.le
    have hR := div_le_div_of_nonneg_right (show (Cells.stop P U b:ℝ) ≤ (n:ℝ) by exact_mod_cast hb₀.2) hU.le
    exact h _ ⟨(min_le_right _ _).trans hL,hR.trans (le_max_left _ _)⟩ (rational_blockCuts_mem P U b hb)

theorem rational_plan_cuts_count {P U L : ℕ} {ell w : ℝ}
    (scale : Cells.Scale P U L ell w) (p : ℝ[X])
    (hDegree : (p.natDegree:ℝ) ≤ (P:ℝ)^(0.120:ℝ)) :
    ((rationalPlanCuts P U p).card:ℝ) ≤ 18*(P:ℝ)^(0.120:ℝ) := by
  have ht : (slowThresholds P).card ≤ 7 := by
    unfold slowThresholds
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_five)))
  have h₀ : ((rationalClassCuts p (slowThresholds P)).card:ℝ) ≤ 14*(P:ℝ)^(0.120:ℝ) := by
    have H := (rationalClassCuts_card p (slowThresholds P)).trans
      (Nat.mul_le_mul_right (2*p.natDegree) ht)
    have H' : ((rationalClassCuts p (slowThresholds P)).card:ℝ) ≤ 14*(p.natDegree:ℝ) := by
      exact_mod_cast (show (rationalClassCuts p (slowThresholds P)).card ≤ 14*p.natDegree by omega)
    exact H'.trans (mul_le_mul_of_nonneg_left hDegree (by norm_num))
  have h₁ : ((rationalBlockCuts P U).card:ℝ) ≤ 4*(P:ℝ)^(0.120:ℝ) := by
    have H := (Finset.card_image_le (s:=insert (Cells.blocks P U).card (Cells.blocks P U))
      (f:=fun b => (Cells.stop P U b:ℝ)/U)).trans (Finset.card_insert_le _ _)
    have H' : ((rationalBlockCuts P U).card:ℝ) ≤ ((Cells.blocks P U).card:ℝ)+1 := by
      exact_mod_cast H
    have Hb := Cells.blocks_bound scale
    have hc := mul_le_mul_of_nonneg_left (scale.toLarge.raise (show (0.07:ℝ)≤0.120 by norm_num))
      (by norm_num : (0:ℝ)≤3)
    have hOne := Real.one_le_rpow scale.toLarge.one (by norm_num : (0:ℝ)≤0.120)
    linarith only [H',Hb,hc,hOne]
  have H := Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_union_le (rationalClassCuts p (slowThresholds P))
    (rationalBlockCuts P U))
  rw [Nat.cast_add] at H
  exact H.trans ((add_le_add h₀ h₁).trans_eq (by ring))

end KAM.III