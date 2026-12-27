import KAM.Supplement.ShiftBackground

/-! Compressing a true logarithmic background with an arbitrary positive divisor constant. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III KAM.III.Profile
open Filter Set Real
open scoped Topology
open Wiener (X proj)

def wideWindowGap (γ : ℝ) : ℝ := (128*Real.pi/γ)^2+(γ⁻¹)^2

theorem wide_window_actual_tail {ω γ C t : ℝ} (a : Assumptions ω 2 γ r 0)
    (reg : Shell.Regime ω 2 γ C r) {N : ℕ} (w : Window ω N)
    (ht : 0 < t) (hs : t ≤ Shell.small 2 C r) (f : X) (hf : ‖f‖ ≤ t) :
    ‖Shell.actual ω r 0 f-Shell.actual ω r 0 (proj N f)‖ ≤
      Window.stripFactor r 0 γ * w.eps r 0 * ‖f-proj N f‖ := by
  have hlim := ((actual_limit a reg ht hs hf).sub_const (Shell.actual ω r 0 (proj N f))).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with L hL
  have hNL : N ≤ L := (le_max_left _ _).trans hL
  have hL₀ : 0 < L := (le_max_right _ _).trans hL
  have hparam := w.partial_distance a reg (hf.trans hs) L hNL le_rfl
  have hP := (hparam.1.restrict (by positivity : 0 ≤ (1/64:ℝ)/(L:ℝ))).2.trans hparam.2
  have hcost : 0 ≤ Window.stripFactor r 0 γ*w.eps r 0 :=
    mul_nonneg (Window.stripFactor_pos a).le (w.eps_pos a).le
  have hsum : ‖proj N f‖+‖f-proj N f‖=‖f‖ := Wiener.proj_sum N f
  have hM : ‖proj L f‖-‖proj N f‖ ≤ ‖f-proj N f‖ := by linarith [Wiener.proj_norm L f]
  rw [displacement_norm_zero,map_sub]
  exact hP.trans (mul_le_mul_of_nonneg_left hM hcost)

theorem wide_preliminary_eps_uniform {ω γ : ℝ} (a : Assumptions ω 2 γ r 0)
    {N : ℕ} (w : Window ω N) :
    w.eps r 0 ≤ wideWindowGap γ := by
  let K : ℝ := (N:ℝ)+1
  have hK : 1 ≤ K := first_ge N
  have hK₀ := zero_lt_one.trans_le hK
  have hQ := w.Q_upper a
  have hP : (w.P:ℝ)^2 ≤ (8*K)^2 :=
    pow_le_pow_left₀ w.Ppos.le (w.P_le) 2
  have H : (w.Q:ℝ) ≤ (128*Real.pi/γ)*K^2 := by
    rw [Real.rpow_two] at hQ
    have HH := hQ.trans (mul_le_mul_of_nonneg_left hP (show 0 ≤ 2*Real.pi/γ from div_nonneg (by positivity) a.pos.le))
    exact HH.trans_eq (by ring)
  have hPow := pow_le_pow_left₀ w.Qpos.le H 2
  have hA : (w.Q:ℝ)^2*K^(-r) ≤ (128*Real.pi/γ)^2 := by
    refine (mul_le_mul_of_nonneg_right hPow (by positivity)).trans ?_
    rw [mul_pow,mul_assoc,← pow_mul,← Real.rpow_natCast K,← Real.rpow_add hK₀]
    norm_num
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hK (by norm_num [r]))
  have hB := a.rho_upper N
  rw [sub_zero] at hB
  have hB' : rho ω r N ≤ (γ⁻¹)^2 := hB.trans
    (mul_le_of_le_one_right (sq_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hK (by norm_num [r])))
  unfold Window.eps
  rw [sub_zero,neg_zero,Real.rpow_zero,mul_one]
  exact add_le_add hA hB'

theorem wide_shift_normalized_background {rot γ C t ρ : ℝ} (a : Assumptions rot 2 γ r 0)
    (reg : Shell.Regime rot 2 γ C r) (ht : 0 < t) (ht' : t ≤ Shell.small 2 C r)
    {u : Strip.Seq} (hρ : 0 ≤ ρ) (hu : Mem ρ u) (hur : RealSeq u) (hu₀ : u 0=0)
    (f : X) (hf : ‖f‖ ≤ t)
    (he : ∀ x : ℝ, value (Jet.unpack r f) (Strip.lift u x) =
      value u (x+rot)+value u (x-rot)-2*value u x)
    {M : ℕ} (w : Window rot M) (x : ℝ) :
    |Shell.realLift (axis rot r 0 (proj M f)) x-Strip.lift u x| ≤
      Window.stripFactor r 0 γ*wideWindowGap γ*‖f-proj M f‖ := by
  have hsol := hu.lift_solution hρ hur hu₀ he
  have hS := History.Loud.full_axis a reg (hf.trans ht')
  have hUniq := LiftSolution.unique a.irr (Shell.axis_solution hS (Jet.unpack_real _ _).2)
    (Shell.axis_increasing hS).1 hsol
  have hdis := @displacement_sup_of_norm rot (proj M f) f x
  rw [← hUniq,norm_sub_rev] at hdis
  refine hdis.trans ((wide_window_actual_tail a reg w ht ht' f hf).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (wide_preliminary_eps_uniform a w) (Window.stripFactor_pos a).le) (norm_nonneg _)

theorem wide_shift_compress_background {rot γ C t ρ : ℝ} (a : Assumptions rot 2 γ r 0)
    (reg : Shell.Regime rot 2 γ C r) (ht : 0 < t) (ht' : t ≤ Shell.small 2 C r)
    (hρ : 0 < ρ) {u : Strip.Seq} (hu : Mem (ρ+ρ) u) (huD : Mem (ρ+ρ) (D u))
    (huR : RealSeq u) (hu₀ : u 0=0) (huBound : size (ρ+ρ) u ≤ ρ)
    (huSlope : size (ρ+ρ) (D u) ≤ 1/2) {J K₀ : ℝ}
    (hPrice : ∀ {F : Strip.Seq}, Mem ρ F → RealSeq F → F 0=0 →
      (∀ x : ℝ, value F (Strip.lift u x)=value u (x+rot)+value u (x-rot)-2*value u x) →
      ∃ f : X, Jet.unpack r f=F ∧ ‖f‖ ≤ K₀*J)
    (hFit : K₀*J ≤ t) (M : ℕ) :
    ∃ G : X, proj M G=G ∧ ‖G‖ ≤ K₀*J ∧ ∀ x : ℝ,
      |Shell.realLift (axis rot r 0 G) x-Strip.lift u x| ≤
        (Window.stripFactor r 0 γ*wideWindowGap γ)*shiftTailConstant ρ*(4*ρ)*
          Real.exp (-(Real.pi*ρ*M)) := by
  obtain ⟨F,hF,hFsize,hFR,hF₀,hFid⟩ := shift_analytic_force hρ hρ.le hu huD huBound huSlope huR rot
  obtain ⟨f,hf,hfCost⟩ := hPrice hF hFR hF₀ hFid
  have hFT : ‖f‖ ≤ t := hfCost.trans hFit
  have hFTail := shift_analytic_tail hρ f (hf.symm ▸ hF) M
  refine ⟨proj M f,Wiener.proj_idem _ _,(Wiener.proj_norm _ _).trans hfCost, fun x => ?_⟩
  have hu' := (hu.restrict (by linarith : ρ ≤ ρ+ρ)).1
  have hh := wide_shift_normalized_background a reg ht ht' hρ.le hu' huR hu₀ f hFT
    (by rw [hf]; exact hFid) (KAM.II.window a.irr M) x
  have hWin := (Window.stripFactor_pos a).le
  let KWin := Window.stripFactor r 0 γ*wideWindowGap γ
  have hKWin : 0 ≤ KWin := by unfold KWin wideWindowGap; positivity
  refine hh.trans ((mul_le_mul_of_nonneg_left hFTail hKWin).trans ?_)
  rw [hf]
  have hCut := mul_le_mul_of_nonneg_left
    (hFsize.trans (mul_le_mul_of_nonneg_left huBound (by norm_num : (0:ℝ)≤4)))
    (show 0 ≤ (KWin*shiftTailConstant ρ)*Real.exp (-(Real.pi*ρ*M)) by unfold shiftTailConstant; positivity)
  calc
    _ = ((KWin*shiftTailConstant ρ)*Real.exp (-(Real.pi*ρ*M)))*size ρ F := by ring
    _ ≤ ((KWin*shiftTailConstant ρ)*Real.exp (-(Real.pi*ρ*M)))*(4*ρ) := hCut
    _ = _ := by unfold KWin; ring

theorem wide_shift_log_background {rot γ C : ℝ} (a : Assumptions rot 2 γ r 0)
    (reg : Shell.Regime rot 2 γ C r) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/4) :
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
  let B₂ := (Window.stripFactor r 0 γ*wideWindowGap γ)*shiftTailConstant ρ*(4*ρ)
  let B := 1+K₀*A+B₂+C₀
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hM₀ : 0 < M₀ := by unfold M₀; positivity
  have hB₂ : 0 ≤ B₂ := by unfold B₂ shiftTailConstant wideWindowGap; positivity [(Window.stripFactor_pos a).le]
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
  obtain ⟨G,hGM,hGC,hSup⟩ := wide_shift_compress_background a reg ht le_rfl hρ hu huD huR hu₀ huBound huSlope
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
