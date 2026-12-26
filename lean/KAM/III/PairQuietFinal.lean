import KAM.III.PairQuietReady

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II KAM.III.Flow KAM.III.Lattice Filter
open Wiener (X proj)
open scoped Topology

def QuietNearLaw (ω C R : ℝ) : Prop :=
  ∀ᶠ j in atTop, (blocks j).loud=false →
    let b := blocks j
    let p := (b.P.curr:ℝ)
    ∀ {L : ℕ} {l : ℝ} {F : X} {ξ J B : Seq},
      Cells.Scale b.P.curr b.U.curr L l 0 →
      QuietReduction ω b.t b.U.curr p ⌊High.H p⌋₊ ⌊High.M p⌋₊ F ξ J B →
      Cells.Actual b.U.curr ω p (quietPhysicalFactor*b.t) quietEndpointCost
        (Relative.prefixLift ω F ⌊High.H p⌋₊) (keep b.U.curr ξ) J B →
      Cells.SlowSource ω p C (Relative.prefixLift ω F ⌊High.H p⌋₊) →
      Cells.Signed b.P.curr b.U.curr L l quietEndpointCost R
        (Relative.prefixLift ω F ⌊High.H p⌋₊) (keep b.U.curr ξ) J B

theorem quiet_k_large :
    ∀ᶠ j in atTop, ((blocks j).P.curr:ℝ)^(1.505-b₀) ≤ (blocks j).k := by
  let a := 1.505-b₀
  have ha : 0 < alpha-a := by norm_num [a,b₀,alpha]
  have ht := tendsto_atTop.mp ((tendsto_rpow_atTop ha).comp blocks_P_tendsto) 2
  filter_upwards [ht] with j hj
  let p := ((blocks j).P.curr:ℝ)
  have hp : 0 < p := Nat.cast_pos.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hh := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hp.le a)
  change p^a*2 ≤ p^a*p^(alpha-a) at hh
  rw [← Real.rpow_add hp,show a+(alpha-a)=alpha by ring] at hh
  have hk := (blocks j).k_bounds.1
  change p^a ≤ (blocks j).k
  change p^alpha/2 ≤ (blocks j).k at hk
  linarith only [hh,hk]

theorem Realization.quiet_certificate_with_near {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (hNear : ∀ R ≥ 1, QuietNearLaw ω C R) : QuietCertificate hw := by
  obtain ⟨R,hR,hReady⟩ := quiet_layer_readiness
  obtain ⟨A,hA,hLow⟩ := Cells.low_estimate
  have hSmall : 0 < Shell.small 2 C r := Shell.small_pos 2 reg.positive r
  have hRotate := rotationGlobalConstant_pos reg.positive
  have hInv : 0 < slowInverseConstant := by
    unfold slowInverseConstant
    exact mul_pos (mul_pos (prefixSingleFactor_pos (by norm_num) (by norm_num))
      (Real.sqrt_pos_of_pos spacingConstant_pos)) (by positivity)
  have hInverse : 0 < logTailConstant slowInverseConstant := by unfold logTailConstant; positivity
  have hT₁ := blocks_t_zero.eventually_le_const hSmall
  have hT₂ := blocks_t_zero.eventually_le_const zero_lt_one
  have hT₃ := blocks_t_zero.eventually_le_const (show 0 < 1/(4*rotationGlobalConstant C) by positivity)
  have hT₄ := blocks_t_zero.eventually_le_const (show 0 < (1/32)/logTailConstant slowInverseConstant by positivity)
  apply h.quiet_certificate_of_scaled_truncated reg (A:=A+3) (by positivity) hSmall
  filter_upwards [h.quiet_cell_actual reg,hNear R hR,blocks_P_tendsto.eventually hReady,
    quiet_k_large,hT₁,hT₂,hT₃,hT₄] with j hActual hNear hReady hBig hT₁ hT₂ hT₃ hT₄
  intro hq L hKL hQ hL F _ hF
  let b := blocks j
  let p := (b.P.curr:ℝ)
  let K := ⌊High.H p⌋₊
  let N := ⌊High.M p⌋₊
  let f := proj N F
  obtain ⟨hp,hp₁,hCost,hCount,hLayers⟩ := hReady
  have hNp : (N:ℝ) ≤ High.M p := Nat.floor_le (by unfold High.M; positivity)
  have hK : 0 < K := (High.natural_split hp.one).1
  have hKN : K ≤ N := (High.natural_split hp.one).2.1
  have hN : 0 < N := hK.trans_le hKN
  have hf : ‖f‖ ≤ b.t := (Wiener.proj_norm N F).trans hF
  have hf₁ : ‖f‖ ≤ Shell.small 2 C r := hf.trans hT₁
  have hf₂ : ‖f‖ ≤ 1 := hf.trans hT₂
  have hf₃ : 4*rotationGlobalConstant C*‖f‖ ≤ 1 := by
    have H := ((le_div_iff₀ (by positivity : 0 < 4*rotationGlobalConstant C)).mp (hf.trans hT₃))
    rwa [mul_comm] at H
  have hf₄ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32 := by
    have H := (le_div_iff₀ hInverse).mp (hf.trans hT₄)
    rwa [mul_comm] at H
  have src : Cells.SlowSource ω p C (Relative.prefixLift ω f K) := ⟨f,rfl,hf₁,hf₂,hf₃,hf₄⟩
  have hFproj : proj N f=f := Wiener.proj_idem N F
  have hReal := (finite_prefix reg hw le_rfl hN hf₁ hFproj).1
  have hMem := on_axis hReal (by positivity)
  have hCont : Continuous (Shell.realLift (axis ω r 0 f)) :=
    continuous_iff_continuousAt.mpr fun x => (Shell.axis_lift_deriv hMem x).continuousAt
  obtain ⟨l,hScale⟩ := quiet_scale hp hp₁ (hBig.trans (Nat.cast_le.mpr hKL)) hL
  obtain ⟨ξ,J,B,hRe,hD⟩ := hActual hq hKN hNp hFproj hf
  have hs := hNear hq hScale hRe hD src
  obtain ⟨layers,stack⟩ := hLayers hScale.mesh_lo hD.data
  have hEq (x : ℝ) : |Shell.realLift (axis ω r 0 f) x-
      Cells.model (Relative.prefixLift ω f K) (keep b.U.curr ξ) J B x| ≤ p^(-2.18:ℝ) := by
    have H := hRe.identity x
    rw [hRe.transmitted.diag] at H
    unfold Cells.model
    rw [← sub_sub,← sub_sub]
    exact H.trans (Real.rpow_le_rpow_of_exponent_le hp.one (by norm_num))
  change centralMass b.P.curr L (carrier (L:ℤ) (axis ω r 0 f)) ≤ _
  rw [Cells.target_sum]
  simp_rw [KAM.III.carrier_coefficient hMem.mem (Jet.unpack_real _ _).2]
  have H := Cells.from_signed hScale hD.data hCost hCount hLow hs layers stack hCont hEq
  refine H.trans ?_
  let e := 1+(L:ℝ)/kStar p
  have he : 1 ≤ e := le_add_of_nonneg_right (div_nonneg (by positivity) (kStar_pos hp.pos).le)
  have hr : Positive.residualScale p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp.one (by norm_num [Positive.residualScale,c₀])
  change 1+(A+2)*e*Positive.residualScale p ≤ (A+3)*e
  have hh := mul_le_of_le_one_right (mul_nonneg (by positivity : 0 ≤ A+2) (zero_le_one.trans he)) hr
  linarith only [hh,he]

end KAM.III.History
