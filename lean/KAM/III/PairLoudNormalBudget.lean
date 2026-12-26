import KAM.III.PairLoudNormalChange
import KAM.III.PairLoudInverseBudget

noncomputable section
namespace KAM.III.History.LoudPhase
open KAM.III.History.Loud MeasureTheory Set

theorem IteratedBudget.deriv' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {B : ℝ} {f : ℝ → F} (h : IteratedBudget (n+1) B f) :
    IteratedBudget n B (deriv f) := by
  simpa only [fderiv_apply_one_eq_deriv,norm_one,mul_one] using h.direction (1:ℝ)

theorem normal_amplitude_budget :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {η : ℝ},
      IteratedBudget 3 (1/2) (fun x => normalCorrection (η,x)) →
    ∃ v : ℝ → ℝ, Differentiable ℝ v ∧ StrictMono (normalMap η) ∧
        Function.RightInverse v (normalMap η) ∧ Function.LeftInverse v (normalMap η) ∧
        ∀ {A : ℝ → ℂ} {M : ℝ}, IteratedBudget 2 M A →
        (∀ x, A x ≠ 0 → |x| ≤ 1) →
        IteratedBudget 2 (C*M) (pullAmplitude v A) ∧
        (∀ x, A (v x) ≠ 0 → |x| ≤ 2) ∧
        (2/3:ℝ)*‖A 0‖ ≤ ‖pullAmplitude v A 0‖ := by
  obtain ⟨K,hK,hInv⟩ := inverse_iterated_budget (E:=ℝ) 3
  let D := 1+K/2
  have hD : 1 ≤ D := by dsimp [D]; linarith only [hK]
  refine ⟨max 1 (binomBudget 2*D*(2*D^2)),le_max_left _ _,fun {η} h => ?_⟩
  obtain ⟨hDer,hm,v,hCv,hR,hL⟩ := normalMap_control h
  have hd := hCv.differentiable (by norm_cast)
  refine ⟨v,hd,hm,hR,hL,fun {A M} hA hS => ?_⟩
  let s (x : ℝ) := v x-x
  have hs : ∀ x, s x = -normalCorrection (η,inverseShift (1:ℝ) s x) := by
    intro x
    have hEq : inverseShift (1:ℝ) s x = v x := by unfold inverseShift s; simp
    have hh := hR x
    change v x+normalCorrection (η,v x)=x at hh
    rw [hEq]
    unfold s
    linarith only [hh]
  have hBudget := hInv 1 _ s _ h (hCv.sub contDiff_id) (by norm_num) hs
  have hV (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) (x : ℝ) :
      ‖iteratedFDeriv ℝ j v x‖ ≤ D := by
    have H := hBudget.add_id_deriv j hj hj' x
    rw [show id+s=v by funext x; dsimp [s]; ring] at H
    exact H.trans_eq (by simp [D,div_eq_mul_inv])
  have hVD : IteratedBudget 2 D (deriv v) := by
    have hc : ContDiff ℝ 2 (fun x => fderiv ℝ v x (1:ℝ)) :=
      (ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).contDiff.comp (hCv.fderiv_right (by norm_num))
    refine ⟨hc,fun j hj x => ?_⟩
    have H := hV (j+1) (by omega) (by omega) x
    have hEq : ‖iteratedFDeriv ℝ j (deriv v) x‖ ≤ ‖iteratedFDeriv ℝ (j+1) v x‖ := by
      let L := ContinuousLinearMap.apply ℝ ℝ (1:ℝ)
      have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun g => by simpa [L] using g.le_opNorm (1:ℝ))
      change ‖iteratedFDeriv ℝ j (L ∘ fderiv ℝ v) x‖ ≤ _
      have hD' : ContDiff ℝ 2 (fderiv ℝ v) := hCv.fderiv_right (by norm_num)
      rw [L.iteratedFDeriv_comp_left hD'.contDiffAt (by exact_mod_cast hj)]
      exact (L.norm_compContinuousMultilinearMap_le _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hL).trans_eq (norm_iteratedFDeriv_fderiv ..))
    exact hEq.trans H
  have hAv := hA.comp (hCv.of_le (by norm_num)) hD (fun j hj hj' x => hV j hj (by omega) x)
  refine ⟨(hVD.smul hAv).mono ?_,?_,?_⟩
  · calc
      _ = (binomBudget 2*D*(2*D^2))*M := by norm_num; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hA.nonneg
  · intro x hx
    have hB := hS (v x) hx
    have hR' : normalMap η (-2)= -2 ∧ normalMap η 2=2 := by
      constructor <;> simp [normalMap,normalCorrection,interior_zero (a:=(-2:ℝ)) (b:=(-1:ℝ))
        (c:=(1:ℝ)) (d:=(2:ℝ)) (by norm_num) (by norm_num)]
    have hB' := abs_le.mp hB
    have hh := hm.monotone (show (-2:ℝ) ≤ v x by linarith [hB'.1])
    have hh' := hm.monotone (show v x ≤ (2:ℝ) by linarith [hB'.2])
    rw [hR'.1,hR] at hh
    rw [hR'.2,hR] at hh'
    exact abs_le.mpr ⟨hh,hh'⟩
  · have h0 : normalMap η 0=0 := by rw [normalMap_inner η 0 (by norm_num)]; simp [stationaryCoordinate]
    have hv0 : v 0=0 := (congrArg v h0.symm).trans (hL 0)
    have hDc : Differentiable ℝ (normalMap η) := differentiable_id.add (h.1.differentiable (by norm_cast))
    have hprod := normalMap_inverse_deriv hd hDc hR 0
    have hpos : 0 < deriv (normalMap η) (v 0) := (by norm_num : (0:ℝ)<1/2).trans_le (hDer (v 0)).1
    have hvl : (2/3:ℝ) ≤ deriv v 0 := by
      have heq : deriv v 0=1/deriv (normalMap η) (v 0) :=
        (eq_div_iff hpos.ne').mpr (by linarith only [hprod,mul_comm (deriv v 0) (deriv (normalMap η) (v 0))])
      rw [heq,le_div_iff₀ hpos]
      linarith only [(hDer (v 0)).2]
    rw [pullAmplitude,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith only [hvl]),hv0]
    exact mul_le_mul_of_nonneg_right hvl (norm_nonneg _)

end KAM.III.History.LoudPhase
