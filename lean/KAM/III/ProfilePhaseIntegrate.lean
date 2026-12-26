import KAM.III.ProfilePhaseColumn
import KAM.III.ProfileRealizationTruncate
import KAM.III.ProfileTestPrefix

/-! Integration of the phase-force derivative along the genuine physical branch. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Set
open Wiener (X proj)

theorem integrate_phase_force {ω C J A B : ℝ} {G H : X} {S : ℕ}
    (reg : Shell.Regime ω 2 1 C r) (hw : Irrational ω) (hS : 0 < S)
    (hG : proj S G=G) (hH : proj S H=H) (hFit : ‖G‖+‖H‖ ≤ Shell.small 2 C r)
    (hc₁ : SingleCost ω ((1/128:ℝ)/S) J) (hc₂ : SingleCost ω ((1/512:ℝ)/S) J)
    (hAxis : ∀ x : ℝ, |Shell.realLift (axis ω r 0 G) x-x| ≤ B)
    (hMass : Shell.K 2 C r*(‖G‖+‖H‖) ≤ A) :
    let M := size (2/S) (Jet.unpack r H)
    let V := B+120*J^2*M+((1/128:ℝ)/S)*A
    ‖Shell.actual ω r 0 (G+H)-Shell.actual ω r 0 G-column ω r 0 0 H‖ ≤
      J^2*M*(1960*A+120*(S:ℝ)*V) := by
  let ρ := (1/128:ℝ)/S
  let M := size (2/S) (Jet.unpack r H)
  let V := B+120*J^2*M+ρ*A
  let f (y : ℝ) := G+y • H
  let u (y : ℝ) := axis ω r 0 (f y)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hR : ρ ≤ (1/32:ℝ)/S := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hM : 0 ≤ M := size_nonneg _ _
  have hA : 0 ≤ A := (mul_nonneg ((Shell.K_pos 2 reg.positive r).le) (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans hMass
  have hFit' (y : ℝ) (hy : |y| ≤ 1) : ‖f y‖ ≤ ‖G‖+‖H‖ := by
    unfold f
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg H) hy) _
  have hProj (y : ℝ) : proj S (f y)=f y := by dsimp [f]; rw [map_add,map_smul,hG,hH]
  have hDeriv (y : ℝ) (hy : |y|≤1) :
      HasDerivAt (fun z => Shell.actual ω r 0 (f z)) (column ω r 0 (f y) H) y :=
    Recovery.shift_deriv (column_derivative reg hw le_rfl hS ((hFit' y hy).trans hFit) (hProj y) hH)
  have hAxisGap (y : ℝ) (hy : |y| ≤ 1) :
      ‖Shell.actual ω r 0 (f y)-Shell.actual ω r 0 G‖ ≤ 120*J^2*M := by
    have hPath := strip_path (u:=u) (v:=fun z => Jet.unpack 0 (column ω r 0 (f z) H)) (t:=y)
      (fun z hz k => (readRow 0 k).hasFDerivAt.comp_hasDerivAt z
        (hDeriv z ((abs_le.mpr hz).trans hy)))
      (fun z hz => column_each reg hw le_rfl hS
        ((hFit' z ((abs_le.mpr hz).trans hy)).trans hFit) (hProj z) hH hc₁)
    rw [displacement_norm_zero,map_sub]
    change size 0 (u y-axis ω r 0 G) ≤ _
    have hzero : u 0 = axis ω r 0 G := by simp [u,f]
    rw [← hzero]
    exact ((hPath.1.restrict (by positivity : 0≤(1/64:ℝ)/S)).2.trans hPath.2).trans
      (mul_le_of_le_one_right (by positivity) hy)
  have hProfile (y : ℝ) (hy : |y| ≤ 1) :
      SupBound ρ V (u y) ∧ size ρ (D (u y)) ≤ A := by
    obtain ⟨hh,hd⟩ := finite_prefix reg hw le_rfl hS ((hFit' y hy).trans hFit) (hProj y)
    have hsol := shrink_solution hh hR
    have hD := ((hh.deriv.restrict hR).2.trans hd).trans
      ((mul_le_mul_of_nonneg_left (hFit' y hy) ((Shell.K_pos 2 reg.positive r).le)).trans hMass)
    have hU := strip_sup_of_axis hρ hsol.mem hsol.deriv (Jet.unpack_real _ _).2 (B:=B+120*J^2*M)
      (fun x => by
        have H := (displacement_sup_of_norm (f:=f y) (g:=G) x).trans (hAxisGap y hy)
        change |Shell.realLift (u y) x-Shell.realLift (axis ω r 0 G) x| ≤ _ at H
        have hh : (eval (u y) x).re =
            (Shell.realLift (u y) x-Shell.realLift (axis ω r 0 G) x)+
              (Shell.realLift (axis ω r 0 G) x-x) := by unfold Shell.realLift; ring
        rw [hh]
        exact ((abs_add_le _ _).trans (add_le_add H (hAxis x))).trans_eq (by ring))
    exact ⟨fun z hz => (hU z hz).trans (add_le_add_right (mul_le_mul_of_nonneg_left hD hρ.le) _),hD⟩
  let q := column ω r 0 0 H
  let R (y : ℝ) := Shell.actual ω r 0 (f y) - y • q
  have hWithin (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt R (column ω r 0 (f y) H-q) (Icc 0 1) y := by
    have ha : |y| ≤ 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
    have hq : HasDerivAt (fun z : ℝ => z • q) q y := by
      simpa only [one_smul] using (hasDerivAt_id' y).smul_const q
    exact ((hDeriv y ha).fun_sub hq).hasDerivWithinAt
  have hBound (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      ‖column ω r 0 (f y) H-q‖ ≤ J^2*M*(1960*A+120*(S:ℝ)*V) := by
    have ha : |y| ≤ 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
    obtain ⟨hSup,hSl⟩ := hProfile y ha
    have h := phase_force_column reg hw hS ((hFit' y ha).trans hFit) (hProj y) hH hc₂ hSup
    rw [displacement_norm_zero,map_sub]
    unfold q
    rw [column_flat reg hw le_rfl hS hH]
    exact h.trans (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
  have hfin := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hWithin hBound
    (by norm_num : (0:ℝ) ∈ Icc 0 1) (by norm_num : (1:ℝ) ∈ Icc 0 1)
  simpa [R,f,q,sub_right_comm,M,V,ρ] using hfin

end KAM.III.Profile
