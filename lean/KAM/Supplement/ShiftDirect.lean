import KAM.Supplement.ShiftPair
import KAM.III.ProfileRealizedPhase

/-! Direct realization of any fixed phase on the observed P-lattice. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III KAM.III.Profile
open Wiener (X proj)

theorem shift_unpack_zero_mem (x : X) : Strip.Mem 0 (Jet.unpack 0 x) := by
  unfold Strip.Mem Strip.mass
  simp only [Strip.weight,zero_mul,mul_zero,Real.exp_zero,one_mul]
  change Summable (fun k => ‖Wiener.coeff (Wiener.weight 0) x.val k‖)
  simpa only [Wiener.Mem,Wiener.weight,Real.rpow_zero,one_mul] using
    Wiener.mem_coeff (Wiener.weight_pos 0) x.val

theorem shift_displacement_read_le (x : X) (y : ℝ) :
    |(eval (Jet.unpack 0 x) y).re| ≤ ‖x‖ := by
  rw [displacement_norm_zero]
  exact (Complex.abs_re_le_norm _).trans ((shift_unpack_zero_mem x).eval_bound (by simp))

theorem shift_direct_force {ω C Q L J : ℝ} {P d S : ℕ}
    (reg : Shell.Regime ω 2 1 C r) (hw : Irrational ω)
    (hP : 0 < P) (hQ : 0 < Q) (hL : Q / 2 ≤ L) (hS : 0 < S) (hDS : P*d ≤ S)
    (herr : err ω (P:ℤ) ≤ Q⁻¹) (p : Phase) (hdeg : degree d p)
    (hFit : 2*Real.pi*(P:ℝ)^r/(Q/2)^3*p.cost ≤ Shell.small 2 C r)
    (hc₁ : SingleCost ω ((1/128:ℝ)/S) J) (hc₂ : SingleCost ω ((1/512:ℝ)/S) J) :
    ∃ G : X, Jet.unpack r G = Jet.delta ω (phaseDisplacement P L p) ∧ proj (P*d) G=G ∧
      ‖G‖ ≤ 2*Real.pi*(P:ℝ)^r/(Q/2)^3*p.cost ∧
      ∀ x : ℝ,
        |Shell.realLift (axis ω r 0 G) x-x-p.val ((P:ℝ)*x)/(2*Real.pi*L)| ≤
          let M := (Real.exp (4*Real.pi)*(2*Real.pi)/(Q/2)^3)*p.cost
          let A := Shell.K 2 C r*(2*Real.pi*(P:ℝ)^r/(Q/2)^3*p.cost)
          J^2*M*(1960*A+120*(S:ℝ)*(120*J^2*M+((1/128:ℝ)/S)*A)) := by
  let C₀ := 2*Real.pi*(P:ℝ)^r/(Q/2)^3*p.cost
  let M := (Real.exp (4*Real.pi)*(2*Real.pi)/(Q/2)^3)*p.cost
  let A := Shell.K 2 C r*C₀
  have hQ' : 0 < Q/2 := by positivity
  have hErr : err ω (P:ℤ) ≤ (Q/2)⁻¹ := by
    have he : (Q/2)⁻¹=2*Q⁻¹ := by field_simp
    rw [he]
    linarith only [herr, inv_nonneg.mpr hQ.le]
  obtain ⟨G,hG,hGp,_,hmass⟩ := phase_force_pack hP hQ' hL hErr p hdeg
  have hSproj : proj S G=G := by simpa only [hGp] using proj_embed hDS G
  have hM : size (2/S) (Jet.unpack r G) ≤ M := by
    rw [hG]
    exact phase_force_strip_cost hP hS hDS hQ' hL hErr p hdeg
  have hM₀ : 0 ≤ M := by unfold M; positivity [p.cost_nonneg]
  have hA : 0 ≤ A := by
    unfold A C₀
    positivity [Shell.K_pos 2 reg.positive r, p.cost_nonneg]
  have h0 : Shell.actual ω r 0 0 = 0 := Shell.actual_zero hw r 0
  have hv0 : ∀ x : ℝ, |Shell.realLift (axis ω r 0 0) x-x| ≤ 0 := by
    intro x
    simp [axis, h0, Shell.realLift, eval]
  have hi := integrate_phase_force reg hw hS (G:=0) (H:=G) (A:=A) (B:=0)
    (map_zero _) hSproj (by simpa only [norm_zero,zero_add] using hmass.trans hFit)
    hc₁ hc₂ hv0 (by
      simp only [norm_zero,zero_add]
      exact mul_le_mul_of_nonneg_left hmass (Shell.K_pos 2 reg.positive r).le)
  let M' := size (2/S) (Jet.unpack r G)
  let R := Shell.actual ω r 0 G-column ω r 0 0 G
  have hR : ‖R‖ ≤ J^2*M'*(1960*A+120*(S:ℝ)*(120*J^2*M'+((1/128:ℝ)/S)*A)) := by
    simpa only [M', R,zero_add,h0,sub_zero] using hi
  have hRM : ‖R‖ ≤ J^2*M*(1960*A+120*(S:ℝ)*(120*J^2*M+((1/128:ℝ)/S)*A)) := by
    have hM'₀ : 0 ≤ M' := size_nonneg _ _
    have hj : J^2*M' ≤ J^2*M := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    have hv : 120*J^2*M'+((1/128:ℝ)/S)*A ≤ 120*J^2*M+((1/128:ℝ)/S)*A := by
      have h := mul_le_mul_of_nonneg_left hj (show 0 ≤ (120:ℝ) by norm_num)
      linarith only [h]
    have he : 1960*A+120*(S:ℝ)*(120*J^2*M'+((1/128:ℝ)/S)*A) ≤
        1960*A+120*(S:ℝ)*(120*J^2*M+((1/128:ℝ)/S)*A) :=
      add_le_add (le_refl (1960*A)) (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 120*(S:ℝ)))
    exact hR.trans (mul_le_mul hj he (by positivity) (by positivity))
  have hFlat := column_flat reg hw le_rfl hS hSproj
  change Jet.unpack 0 (column ω r 0 0 G)=flat ω (Jet.unpack r G) at hFlat
  rw [hG,flat_delta_identity hw (phaseDisplacement_zero P L p)] at hFlat
  refine ⟨G,hG,hGp,hmass,fun x => ?_⟩
  have he : (eval (Jet.unpack 0 R) x).re =
      Shell.realLift (axis ω r 0 G) x-x-p.val ((P:ℝ)*x)/(2*Real.pi*L) := by
    unfold R
    rw [map_sub,Jet.eval_sub (shift_unpack_zero_mem _) (shift_unpack_zero_mem _) le_rfl,
      Complex.sub_re,hFlat,eval_phase_displacement hP L p hdeg x]
    unfold Shell.realLift axis
    ring
  rw [← he]
  exact (shift_displacement_read_le R x).trans hRM

end KAM.Supplement
