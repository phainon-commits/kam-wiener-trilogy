import KAM.Supplement.ShiftRampBounds

/-! Quantitative scale constraints for logarithmic truncation of the genuine force. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III KAM.III.Profile
open Wiener (X proj)
open Set Filter
open scoped Topology ContDiff

theorem shift_log_bounds {c P : ℝ} (hc : 0 < c) (hP : Real.exp 1 ≤ P) :
    let ρ := 1/(4000*Real.pi*c)
    let m := 10/(Real.pi*ρ)
    let N := ⌈c*Real.log P⌉₊
    let M := ⌈m*Real.log P⌉₊
    (M:ℝ) ≤ (m+1)*Real.log P ∧
    Real.exp (2*Real.pi*(ρ+ρ)*N) ≤ Real.exp (4*Real.pi*ρ)*P^(0.001:ℝ) ∧
    Real.exp (-(Real.pi*ρ*M)) ≤ P^(-10:ℝ) := by
  let ρ := 1/(4000*Real.pi*c)
  let m := 10/(Real.pi*ρ)
  let N := ⌈c*Real.log P⌉₊
  let M := ⌈m*Real.log P⌉₊
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hm : 0 < m := by unfold m; positivity
  have hP₀ := (Real.exp_pos 1).trans_le hP
  have hlog : 1 ≤ Real.log P := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hP
  have hLog₀ : 0 ≤ Real.log P := zero_le_one.trans hlog
  have hn : (N:ℝ) ≤ c*Real.log P+1 := (Nat.ceil_lt_add_one (mul_nonneg hc.le hLog₀)).le
  have hM : (M:ℝ) ≤ (m+1)*Real.log P := by
    have hm := Nat.ceil_lt_add_one (mul_nonneg hm.le hLog₀)
    change (M:ℝ) < m*Real.log P+1 at hm
    nlinarith only [hm,hlog]
  refine ⟨hM,?_,?_⟩
  · rw [Real.rpow_def_of_pos hP₀,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hr : 4*Real.pi*ρ*c=(0.001:ℝ) := by unfold ρ; field_simp [Real.pi_ne_zero,hc.ne']; norm_num
    have hq := mul_le_mul_of_nonneg_left hn (show 0 ≤ 4*Real.pi*ρ by positivity)
    have hh := congrArg (fun x : ℝ => x*Real.log P) hr
    nlinarith only [hq,hh]
  · rw [Real.rpow_def_of_pos hP₀]
    apply Real.exp_le_exp.mpr
    have hM := mul_le_mul_of_nonneg_left (Nat.le_ceil (m*Real.log P)) (show 0 ≤ Real.pi*ρ by positivity)
    have hq : Real.pi*ρ*(m*Real.log P)=10*Real.log P := by unfold m; field_simp [Real.pi_ne_zero,hρ.ne']
    rw [hq] at hM
    change 10*Real.log P ≤ Real.pi*ρ*(M:ℝ) at hM
    change -(Real.pi*ρ*(M:ℝ)) ≤ Real.log P*(-10)
    linarith only [hM]

theorem shift_compress_background {rot C t ρ : ℝ} (a : Assumptions rot 2 1 r 0)
    (reg : Shell.Regime rot 2 1 C r) (ht : 0 < t) (ht' : t ≤ Shell.small 2 C r)
    (hρ : 0 < ρ) {u : Strip.Seq} (hu : Mem (ρ+ρ) u) (huD : Mem (ρ+ρ) (D u))
    (huR : RealSeq u) (hu₀ : u 0=0) (huBound : size (ρ+ρ) u ≤ ρ)
    (huSlope : size (ρ+ρ) (D u) ≤ 1/2) {J K₀ : ℝ}
    (hPrice : ∀ {F : Strip.Seq}, Mem ρ F → RealSeq F → F 0=0 →
      (∀ x : ℝ, value F (Strip.lift u x)=value u (x+rot)+value u (x-rot)-2*value u x) →
      ∃ f : X, Jet.unpack r f=F ∧ ‖f‖ ≤ K₀*J)
    (hFit : K₀*J ≤ t) (M : ℕ) :
    ∃ G : X, proj M G=G ∧ ‖G‖ ≤ K₀*J ∧ ∀ x : ℝ,
      |Shell.realLift (axis rot r 0 G) x-Strip.lift u x| ≤
        (Window.stripFactor r 0 1*((128*Real.pi)^2+1))*shiftTailConstant ρ*(4*ρ)*
          Real.exp (-(Real.pi*ρ*M)) := by
  obtain ⟨F,hF,hFsize,hFR,hF₀,hFid⟩ := shift_analytic_force hρ hρ.le hu huD huBound huSlope huR rot
  obtain ⟨f,hf,hfCost⟩ := hPrice hF hFR hF₀ hFid
  have hFT : ‖f‖ ≤ t := hfCost.trans hFit
  have hFTail := shift_analytic_tail hρ f (hf.symm ▸ hF) M
  refine ⟨proj M f,Wiener.proj_idem _ _,(Wiener.proj_norm _ _).trans hfCost, fun x => ?_⟩
  have hu' := (hu.restrict (by linarith : ρ ≤ ρ+ρ)).1
  have hh := shift_normalized_background a reg ht ht' hρ.le hu' huR hu₀ f hFT
    (by rw [hf]; exact hFid) (KAM.II.window a.irr M) x
  have hWin := (Window.stripFactor_pos a).le
  let KWin := Window.stripFactor r 0 1*((128*Real.pi)^2+1)
  have hKWin : 0 ≤ KWin := by unfold KWin; positivity
  refine hh.trans ((mul_le_mul_of_nonneg_left hFTail hKWin).trans ?_)
  rw [hf]
  have hCut := mul_le_mul_of_nonneg_left
    (hFsize.trans (mul_le_mul_of_nonneg_left huBound (by norm_num : (0:ℝ)≤4)))
    (show 0 ≤ (KWin*shiftTailConstant ρ)*Real.exp (-(Real.pi*ρ*M)) by unfold shiftTailConstant; positivity)
  calc
    _ = ((KWin*shiftTailConstant ρ)*Real.exp (-(Real.pi*ρ*M)))*size ρ F := by ring
    _ ≤ ((KWin*shiftTailConstant ρ)*Real.exp (-(Real.pi*ρ*M)))*(4*ρ) := hCut
    _ = _ := by unfold KWin; ring

theorem shift_scaled_ramp {ε A ampl ρ : ℝ} (hε : 0 < ε) (n : ℕ)
    (hSm : ContDiff ℝ ∞ (value (shiftRamp ε n)))
    (hJet : ∀ m ≤ (24:ℕ), ∀ x : ℝ, |iteratedDeriv m (value (shiftRamp ε n)) x| ≤ A)
    (hSz : size (ρ+ρ) (shiftRamp ε n) ≤ A*Real.exp (2*Real.pi*(ρ+ρ)*n))
    (hD : size (ρ+ρ) (D (shiftRamp ε n)) ≤ A*Real.exp (2*Real.pi*(ρ+ρ)*n))
    (hSmall : |ampl| *(A*Real.exp (2*Real.pi*(ρ+ρ)*n)) ≤ min ρ (1/2)) :
    let u : Strip.Seq := (ampl:ℂ) • shiftRamp ε n
    Mem (ρ+ρ) u ∧ Mem (ρ+ρ) (D u) ∧ RealSeq u ∧ u 0=0 ∧
      size (ρ+ρ) u ≤ ρ ∧ size (ρ+ρ) (D u) ≤ 1/2 ∧
      ContDiff ℝ ∞ (value u) ∧ (∀ m ≤ (24:ℕ), ∀ x : ℝ, |iteratedDeriv m (value u) x| ≤ A*|ampl|) ∧
      ∀ x : ℝ, value u x=ampl*value (shiftRamp ε n) x := by
  let v := shiftRamp ε n
  let u : Strip.Seq := (ampl:ℂ) • v
  have hv := shiftRamp_mem ε n (ρ+ρ)
  have hu := hv.scale (ampl:ℂ)
  have hDu : D u=(ampl:ℂ) • D v := by unfold u; exact map_smul _ _ _
  have hvD : Mem (ρ+ρ) (D v) := shift_finite_mem (n:=n) (fun j hj => by
    simp [D,Coeff.diagonal_apply,v,shiftRamp_support ε hj]) _
  have huD := hvD.scale (ampl:ℂ)
  rw [← hDu] at huD
  have huR : RealSeq u := by intro j; simp [u,v,shiftRamp_real hε n j]
  have hu₀ : u 0=0 := by simp [u,v,shiftRamp_zero hε]
  have huSize : size (ρ+ρ) u ≤ ρ := by
    rw [hu.2,Complex.norm_real,Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_left hSz (abs_nonneg ampl)).trans hSmall).trans (min_le_left _ _)
  have huSlope : size (ρ+ρ) (D u) ≤ 1/2 := by
    rw [huD.2,Complex.norm_real,Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_left hD (abs_nonneg ampl)).trans hSmall).trans (min_le_right _ _)
  have huV (x : ℝ) : value u x=ampl*value v x := by
    unfold u value
    rw [eval_scale,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have huS : ContDiff ℝ ∞ (value u) := (funext huV).symm ▸ contDiff_const.mul hSm
  refine ⟨hu.1,huD.1,huR,hu₀,huSize,huSlope,huS,fun m hm x => ?_,huV⟩
  rw [funext huV,iteratedDeriv_const_mul_field,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hJet m hm x) (abs_nonneg _)

set_option maxHeartbeats 650000 in
theorem shift_log_background {rot C : ℝ} (a : Assumptions rot 2 1 r 0)
    (reg : Shell.Regime rot 2 1 C r) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/4) :
    ∃ K B : ℝ, 0 < K ∧ 0 < B ∧ ∀ᶠ P : ℝ in atTop, ∀ {ampl : ℝ}, |ampl| ≤ P^(-0.004:ℝ) →
      ∃ (G : X) (M : ℕ), (M:ℝ) ≤ K*Real.log P ∧ proj M G=G ∧ ‖G‖ ≤ B*|ampl| ∧
        (∀ x : ℝ, |Shell.realLift (axis rot r 0 G) x-x| ≤ |ampl| /2+B*P^(-10:ℝ)) ∧
        (∀ x : ℝ, Int.fract x ∈ Icc (2*ε) (1-2*ε) →
          |Shell.realLift (axis rot r 0 G) x-(x+ampl*(Int.fract x-1/2))| ≤
            B*(P^(-10:ℝ)+|ampl| *P^(-4:ℝ))) := by
  obtain ⟨c,C₀,hc,hC₀,hConc⟩ := shiftRamp_concentration hε (hε'.trans (by norm_num))
  obtain ⟨A,hA,hJets⟩ := shiftRamp_cauchy hε (hε'.le.trans (by norm_num))
  obtain ⟨K₀,hK₀,hPrice⟩ := shift_real_force_cost
  let ρ := 1/(4000*Real.pi*c)
  let M₀ := 10/(Real.pi*ρ)
  let B₁ := A*Real.exp (4*Real.pi*ρ)
  let B₂ := (Window.stripFactor r 0 1*((128*Real.pi)^2+1))*shiftTailConstant ρ*(4*ρ)
  let B := 1+K₀*A+B₂+C₀
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hM₀ : 0 < M₀ := by unfold M₀; positivity
  have hB₂ : 0 ≤ B₂ := by unfold B₂ shiftTailConstant; positivity [(Window.stripFactor_pos a).le]
  have hA₀ := zero_le_one.trans hA
  have hPrice₀ : 0 ≤ K₀*A := mul_nonneg hK₀ hA₀
  have hB : 0 < B := by unfold B; positivity
  refine ⟨M₀+1,B,by positivity,hB,?_⟩
  have hpInf := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.004)
  have hqInf := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.003)
  have haCost : Tendsto (fun P : ℝ => A*P^(-0.004:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpInf.const_mul A
  have haStrip : Tendsto (fun P : ℝ => B₁*P^(-0.003:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hqInf.const_mul B₁
  have hfitL : Tendsto (fun P : ℝ => (K₀*A)*P^(-0.004:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpInf.const_mul (K₀*A)
  let t := Shell.small 2 C r
  have ht : 0 < t := Shell.small_pos 2 reg.positive r
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    haCost.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)),
    haStrip.eventually (eventually_lt_nhds (lt_min hρ (by norm_num : (0:ℝ)<1/2))),
    hfitL.eventually (eventually_lt_nhds ht)] with P hP hCost hStrip hFit
  intro ampl hampl
  let n := ⌈c*Real.log P⌉₊
  let M := ⌈M₀*Real.log P⌉₊
  let v := shiftRamp ε n
  let u : Strip.Seq := (ampl:ℂ) • v
  have hP₁ : 1 ≤ P := by
    calc
      1 = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr zero_le_one
      _ ≤ P := hP
  have hP₀ := zero_lt_one.trans_le hP₁
  obtain ⟨hM,hPow,hTrim⟩ := shift_log_bounds hc hP
  change Real.exp (2*Real.pi*(ρ+ρ)*n) ≤ Real.exp (4*Real.pi*ρ)*P^(0.001:ℝ) at hPow
  obtain ⟨hvS,hvJ,hvB⟩ := hJets n
  have hSc : |ampl| *(A*Real.exp (2*Real.pi*(ρ+ρ)*n)) ≤ min ρ (1/2) := by
    have hh : A*Real.exp (2*Real.pi*(ρ+ρ)*n) ≤ B₁*P^(0.001:ℝ) :=
      (mul_le_mul_of_nonneg_left hPow hA₀).trans_eq (by unfold B₁; ring)
    refine (mul_le_mul hampl hh (by positivity) (by positivity)).trans ?_
    rw [mul_left_comm,← Real.rpow_add hP₀,show (-0.004:ℝ)+0.001=-0.003 by norm_num]
    exact hStrip.le
  obtain ⟨hu,huD,huR,hu₀,huBound,huSlope,huSm,huJ,huV⟩ := shift_scaled_ramp hε n
    hvS hvJ (hvB _ (by positivity)).1 (hvB _ (by positivity)).2 hSc
  have hAsm : A*|ampl| ≤ 1/2 := (mul_le_mul_of_nonneg_left hampl hA₀).trans hCost.le
  have hFT : K₀*(A*|ampl|) ≤ t := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hampl hPrice₀).trans hFit.le
  obtain ⟨G,hGM,hGC,hSup⟩ := shift_compress_background a reg ht le_rfl hρ hu huD huR hu₀ huBound huSlope
    (J:=A*|ampl|) (K₀:=K₀) (fun hF hFR hF₀ hFid => hPrice hρ (mul_nonneg hA₀ (abs_nonneg ampl))
      hAsm hF hFR hF₀ huSm (value_periodic u) huJ hFid) hFT M
  have hDist (x : ℝ) : |Shell.realLift (axis rot r 0 G) x-Strip.lift u x| ≤ B₂*P^(-10:ℝ) :=
    (hSup x).trans (mul_le_mul_of_nonneg_left hTrim hB₂)
  have hBP : K₀*A ≤ B := by unfold B; linarith only [hB₂,hC₀.le]
  have hBerr : B₂ ≤ B := by unfold B; linarith only [hPrice₀,hC₀.le]
  have hBc : C₀ ≤ B := by unfold B; linarith only [hPrice₀,hB₂]
  refine ⟨G,M,hM,hGM,hGC.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hBP (abs_nonneg ampl)),?_,?_⟩
  · intro x
    have hh : |Strip.lift u x-x| ≤ |ampl| /2 := by
      rw [Strip.lift,add_sub_cancel_left,huV,abs_mul]
      exact (mul_le_mul_of_nonneg_left (shiftRamp_bound hε n x) (abs_nonneg _)).trans_eq (by ring)
    exact ((abs_sub_le _ (Strip.lift u x) _).trans (add_le_add (hDist x) hh)).trans (by
      linarith only [mul_le_mul_of_nonneg_right hBerr (Real.rpow_nonneg hP₀.le (-10:ℝ))])
  · intro x hx
    have hh : |Strip.lift u x-(x+ampl*(Int.fract x-1/2))| ≤ C₀*(|ampl| *P^(-4:ℝ)) := by
      rw [Strip.lift,add_sub_add_left_eq_sub,huV,← mul_sub,abs_mul]
      exact (mul_le_mul_of_nonneg_left (hConc hP₁ x hx) (abs_nonneg _)).trans_eq (by ring)
    refine ((abs_sub_le _ (Strip.lift u x) _).trans (add_le_add (hDist x) hh)).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hBerr (Real.rpow_nonneg hP₀.le _))
      (mul_le_mul_of_nonneg_right hBc (by positivity))

end KAM.Supplement
