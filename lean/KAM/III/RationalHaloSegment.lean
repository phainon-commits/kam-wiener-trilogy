import KAM.III.RationalCellBand
import KAM.III.RationalTargetScale

noncomputable section
namespace KAM.III
open KAM.I.Strip Set

theorem rational_halo_segment {P : ℝ} {U : ℕ} {I : Cells.Arc U} {x s : ℝ}
    (_hP : 0 < P) (hU : 0 < (U:ℝ)) (hx : x∈Icc I.left I.right)
    (hs : (U:ℝ)*|s| ≤ 2*P^(-(0.091:ℝ))) :
    Icc (min x (x+s)) (max x (x+s)) ⊆ Bright.haloSet P I := by
  let H := Bright.arcHalo P U
  have hH : H=(2*P^(-(0.091:ℝ)))/(U:ℝ) := by
    simp only [H,Bright.arcHalo,Cells.step,div_eq_mul_inv]
  have hS : |s| ≤ H := by rw [hH,le_div_iff₀ hU,mul_comm]; exact hs
  have hC := abs_le.mp hS
  intro y hy
  change (I.left-H ≤ y) ∧ (y ≤ I.right+H)
  refine ⟨(le_min (by linarith [hx.1,abs_nonneg s]) (by linarith [hx.1,hC.1])).trans hy.1,
    hy.2.trans (max_le (by linarith [hx.2,abs_nonneg s]) (by linarith [hx.2,hC.2]))⟩

theorem rational_near_shift_halo_bound {P U ν : ℕ} {μ R w : ℝ}
    (hP : 1 ≤ (P:ℝ)) (hU : 0 < (U:ℝ)) (hUlo : (P:ℝ)^(0.5:ℝ) ≤ 2*U)
    (hUhi : (U:ℝ) ≤ (P:ℝ)^(0.5:ℝ))
    (hν : 0 < ν) (hν' : (ν:ℝ)=(P:ℝ)^μ) (hμ : 0 ≤ μ) (hμ' : μ ≤ 0.156)
    (hR : 0 ≤ R) (hLate : R ≤ (P:ℝ)^(0.19:ℝ)) (hw : 0 ≤ w) (hw' : w ≤ 0.00958)
    {j : ℤ} (hj : j∈Cells.nearby P U ν R w) :
    (U:ℝ)*|Cells.shift P U ν j| ≤ 2*(P:ℝ)^(-(0.091:ℝ)) := by
  have H := (rational_layout_near hP hU hUlo hUhi hν hν' hμ hR hw').2 j hj
  calc
    _ ≤ 2*R*(P:ℝ)^(-0.437+μ-w) := H
    _ ≤ 2*(P:ℝ)^(0.19:ℝ)*(P:ℝ)^(-0.437+μ-w) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLate (by norm_num)) (by positivity)
    _ = 2*(P:ℝ)^(0.19+(-0.437+μ-w)) := by
      rw [mul_assoc,← Real.rpow_add (zero_lt_one.trans_le hP)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) (by norm_num)

end KAM.III
