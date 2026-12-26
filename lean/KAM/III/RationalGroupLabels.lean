import KAM.III.RationalGlobalLabels
import KAM.III.RationalTargetCount
import KAM.III.RationalRegularAverage

noncomputable section
namespace KAM.III
open Classical Finset Set Polynomial KAM.I.Strip

def rationalGroupLabels (P U D : ℕ) (T R w : ℝ) (g : ℤ×ℤ) : Finset ℚ :=
  (rationalPlanLabels P U D T R w).filter (fun q => rationalLabelGroup P U T q=g)

theorem rational_groupLabels_mem {P U D ν : ℕ} {T R w ell : ℝ} {i : Fin 8} {g : ℤ×ℤ}
    (hν : ν∈Finset.Ico 1 D) {j : ℤ} (hj : j∈rationalGroupShifts P U ν R w T ell i g) :
    rationalLabel ν j∈rationalGroupLabels P U D T R w g := by
  obtain ⟨hJ,hKey⟩ := mem_filter.mp hj
  obtain ⟨hnear,hChoice⟩ := mem_filter.mp hJ
  exact mem_filter.mpr ⟨rational_plan_label_mem hν hnear hChoice.2.1 hChoice.2.2.1,hKey⟩

theorem rational_group_n₀_bound {P U D : ℕ} {T R w : ℝ} {g : ℤ×ℤ}
    (hP : 1 < (P:ℝ)) (hw : w ≤ 0.00958)
    (hG : g∈rationalPlanGroups P U D T R w)
    (hSize : ∀ q∈rationalPlanLabels P U D T R w, rationalLabelSize P U T q ≤ (P:ℝ)^(0.050:ℝ)) :
    max 0 (rationalBinExp P g.2+0.01458-w+2*rationalBinExp P g.1) ≤ 0.083 := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hG
  obtain ⟨_,hDen,hPos⟩ := mem_filter.mp hq
  have hScales := rational_plan_label_dyadic hP q hPos
  have hSigma := (Real.rpow_le_rpow_left_iff hP).1 (hScales.2.2.1.trans (hSize q hq))
  have hGamma := (rational_plan_gamma (U:=(U:ℝ)) (W:=T) hP q hDen).2
  exact max_le (by norm_num) (by linarith only [hGamma,hSigma,hw])

theorem rational_group_targets_separated {P U k w : ℝ} {Q : Finset ℚ}
    (hP : 1 ≤ P) (hU : 0 < U) (hkL : P^(-rationalA+w)/4 ≤ |k| * (U/P))
    (hw : w ≤ 0.00958) (hLate : 8 < P^(0.00059:ℝ))
    (hQ : ∀ q∈Q, (q.den:ℝ) ≤ P^(w+0.00012)) :
    ∀ q∈Q, ∀ r∈Q, q≠r →
      2*P^(-(0.025:ℝ)) < |rationalTarget P U k (q:ℝ)-rationalTarget P U k (r:ℝ)| := by
  have hp := zero_lt_one.trans_le hP
  intro q hq r hr hqr
  have H := rational_fine_gap hP (by norm_num : (0:ℝ)<4) rationalA_range.2 hw
    (hQ q hq) (hQ r hr) hqr hkL (by simpa only [show (2:ℝ)*4=8 by norm_num] using hLate)
  have hEq : rationalTarget P U k (q:ℝ)-rationalTarget P U k (r:ℝ)=
      (-k*(U/P))*((q:ℝ)-(r:ℝ)) := by unfold rationalTarget; ring
  rw [hEq,abs_mul,abs_mul,abs_neg,abs_of_pos (div_pos hU hp)]
  exact H

end KAM.III
