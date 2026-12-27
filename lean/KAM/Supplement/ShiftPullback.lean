import KAM.Supplement.ShiftDirect
import KAM.II.LagConvergence
import KAM.I.JetRealize

/-! Genuine normalized force of an analytic displacement and exponential force truncation. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III KAM.III.Profile
open KAM.III.History.LoudPhase
open Wiener (X proj)
open scoped ContDiff ComplexConjugate

theorem shift_delta_size {ρ : ℝ} {u : Strip.Seq} (hu : Mem ρ u) (rot : ℝ) :
    size ρ (Jet.delta rot u) ≤ 4*size ρ u := by
  have h₁ := hu.translate_bound rot
  have h₂ := hu.translate_bound (-rot)
  have h₃ := hu.scale (2:ℂ)
  have h₄ := h₁.1.add h₂.1
  have h₅ := h₄.1.sub h₃.1
  unfold Jet.delta
  have h₆ : ‖(2:ℂ)‖=2 := by norm_num
  rw [h₆] at h₃
  linarith only [h₁.2,h₂.2,h₃.2,h₄.2,h₅.2]

theorem shift_analytic_inverse {ρ R : ℝ} {u : Strip.Seq} (hρ : 0 < ρ) (hR : 0 ≤ R)
    (hu : Mem (ρ+R) u) (hu' : Mem (ρ+R) (D u)) (hsize : size (ρ+R) u ≤ R)
    (hslope : size (ρ+R) (D u) ≤ 1/2) (hr : RealSeq u) :
    ∃ v, Mem ρ v ∧ size ρ v ≤ R ∧ RealSeq v ∧
      Function.LeftInverse (Strip.lift v) (Strip.lift u) ∧
      Function.RightInverse (Strip.lift v) (Strip.lift u) := by
  obtain ⟨hm,he⟩ := hu.scale (-1)
  obtain ⟨hm',he'⟩ := hu'.scale (-1)
  have hneg : D ((-1:ℂ) • u)=(-1:ℂ) • D u := by
    funext i
    simp [D,Coeff.diagonal_apply]
  have hr' : RealSeq ((-1:ℂ) • u) := by intro i; simp [hr i]
  obtain ⟨v,hv,hv',hvr,hh⟩ := inverse_real hρ.le hm
    (show Mem (ρ+R) (D ((-1:ℂ) • u)) by rwa [hneg])
    (by rw [he,norm_neg,norm_one,one_mul]; exact hsize)
    (show size (ρ+R) (D ((-1:ℂ) • u)) ≤ 1/2 by
      rw [hneg,he',norm_neg,norm_one,one_mul]
      exact hslope) hr'
  have hright : Function.RightInverse (Strip.lift v) (Strip.lift u) := by
    intro y
    have hy := hh y
    rw [eval_scale,neg_one_mul,sub_neg_eq_add] at hy
    have hvy : ((Strip.lift v y : ℝ) : ℂ) = y + eval v y := by
      rw [Strip.lift,value,Complex.ofReal_add,hvr.eval_real]
    rw [← hvy] at hy
    exact congrArg Complex.re hy
  exact ⟨v,hv,hv',hvr,fun x => (hu.lift_strict (by linarith) hu' hslope).injective
    (hright (Strip.lift u x)),hright⟩

theorem shift_analytic_force {ρ R : ℝ} {u : Strip.Seq} (hρ : 0 < ρ) (hR : 0 ≤ R)
    (hu : Mem (ρ+R) u) (hd : Mem (ρ+R) (D u)) (hsize : size (ρ+R) u ≤ R)
    (hslope : size (ρ+R) (D u) ≤ 1/2) (huR : RealSeq u) (rot : ℝ) :
    ∃ F : Strip.Seq, Mem ρ F ∧ size ρ F ≤ 4*size (ρ+R) u ∧ RealSeq F ∧ F 0=0 ∧
      ∀ x : ℝ, value F (Strip.lift u x) = value u (x+rot)+value u (x-rot)-2*value u x := by
  obtain ⟨v,hv,hv',hvr,hleft,_⟩ := shift_analytic_inverse hρ hR hu hd hsize hslope huR
  let F := compose (Jet.delta rot u) v
  have hm := Jet.delta_mem rot hu
  have hf : Mem ρ F := (compose_on_ball hρ.le hm hv hv').1
  have hp : 0 < ρ+R := by linarith
  have he (x : ℝ) : eval F x = eval (Jet.delta rot u) (Strip.lift v x) := by
    unfold F
    rw [eval_compose hv (hm.restrict (add_le_add_right hv' ρ)).1 (by simpa using hρ.le),
      Strip.lift,Complex.ofReal_add,value,hvr.eval_real]
  have hrf : RealSeq F := hf.real_of_eval hρ.le fun x => by
    rw [he,Jet.eval_delta rot hu hp.le huR,Complex.ofReal_re]
  have heq (x : ℝ) : value F (Strip.lift u x) = value u (x+rot)+value u (x-rot)-2*value u x := by
    rw [value,he,hleft x,Jet.eval_delta rot hu hp.le huR,Complex.ofReal_re]
  exact ⟨F,hf,(compose_on_ball hρ.le hm hv hv').2.trans (shift_delta_size hu rot),hrf,
    hu.force_zero hp hd hf hρ.le hrf heq,heq⟩

def shiftTailConstant (ρ : ℝ) : ℝ := (7:ℕ).factorial*((ρ/2)⁻¹)^6

theorem shift_analytic_tail {ρ : ℝ} (hρ : 0 < ρ) (f : X) (hf : Mem ρ (Jet.unpack r f))
    (M : ℕ) : ‖f-proj M f‖ ≤
      shiftTailConstant ρ*Real.exp (-(Real.pi*ρ*M))*size ρ (Jet.unpack r f) := by
  let F := Jet.unpack r f
  let C := shiftTailConstant ρ*Real.exp (-(Real.pi*ρ*M))
  have hC : 0 ≤ C := by unfold C shiftTailConstant; positivity
  have hr : ∀ k : ℤ, (Jet.unpack r (f-proj M f)) k=if M<k.natAbs then F k else 0 := by
    intro k
    have h : Jet.unpack r (proj M f) k=if k.natAbs≤M then F k else 0 := Wiener.coeff_proj _ _ _ _
    rw [map_sub,Pi.sub_apply,h]
    by_cases hK : M<k.natAbs
    · rw [if_pos hK,if_neg (not_le_of_gt hK),sub_zero]
    · rw [if_neg hK,if_pos (le_of_not_gt hK),sub_self]
  have hrow (k : ℤ) : Wiener.weight r k*‖if M<k.natAbs then F k else 0‖ ≤ C*Strip.mass ρ F k := by
    by_cases hk : M<k.natAbs
    · rw [if_pos hk]
      have hk₀ : 1 ≤ |(k:ℝ)| := by
        rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
        exact Nat.one_le_cast.mpr (by omega)
      have hMode : |(k:ℝ)| ≤ ‖mode k‖ := by
        rw [norm_mode]
        have hp : 1 ≤ 2*Real.pi := by linarith [Real.two_le_pi]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (abs_nonneg (k:ℝ))]
      have hwt : Wiener.weight r k ≤ ‖mode k‖^6 := by
        unfold Wiener.weight
        rw [max_eq_right hk₀]
        have hpow := Real.rpow_le_rpow_of_exponent_le hk₀ (by norm_num [r] : r≤(6:ℝ))
        rw [Real.rpow_ofNat] at hpow
        exact hpow.trans (pow_le_pow_left₀ (abs_nonneg _) hMode 6)
      have hfactor := factorial_loss (half_pos hρ) k 6
      have hfac : weight (-(ρ/2)) k*‖mode k‖^6 ≤ shiftTailConstant ρ := by
        have hh := mul_le_mul_of_nonneg_left hfactor (show 0 ≤ ((7:ℕ).factorial:ℝ) by positivity)
        unfold shiftTailConstant
        have he : ((7:ℕ).factorial:ℝ)*(weight (-(ρ/2)) k*(‖mode k‖^6/((7:ℕ).factorial:ℝ))) =
          weight (-(ρ/2)) k*‖mode k‖^6 := by field_simp
        exact he.ge.trans hh
      have hExp : weight (-(ρ/2)) k ≤ Real.exp (-(Real.pi*ρ*M)) := by
        unfold weight
        apply Real.exp_le_exp.mpr
        have hK : (M:ℝ) ≤ |(k:ℝ)| := by rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]; exact_mod_cast hk.le
        nlinarith only [mul_le_mul_of_nonneg_left hK (show 0 ≤ Real.pi*ρ by positivity)]
      have hSplit : weight (-(ρ/2)) k*(weight (-(ρ/2)) k*weight ρ k)=1 := by
        rw [← weight_split,← weight_split,show -(ρ/2)+(-(ρ/2)+ρ)=0 by ring]
        simp [weight]
      have hBound := mul_le_mul hExp hfac (mul_nonneg (weight_pos _ _).le (by positivity))
        (Real.exp_pos _).le
      have hp := mul_le_mul_of_nonneg_right hBound (mul_nonneg (weight_pos ρ k).le (norm_nonneg (F k)))
      calc
        _ ≤ ‖mode k‖^6*‖F k‖ := mul_le_mul_of_nonneg_right hwt (norm_nonneg _)
        _ = (weight (-(ρ/2)) k*(weight (-(ρ/2)) k*‖mode k‖^6))*(weight ρ k*‖F k‖) := by
          linear_combination -(‖mode k‖^6*‖F k‖)*hSplit
        _ ≤ _ := hp.trans_eq (by unfold C Strip.mass; ring)
    · rw [if_neg hk,norm_zero,mul_zero]
      exact mul_nonneg hC (mass_nonneg _ _ _)
  rw [Jet.unpack_norm r]
  unfold Wiener.size
  simp_rw [hr]
  have hsm := hf.summable.mul_left C
  have hh := hsm.of_nonneg_of_le (fun k => mul_nonneg (Wiener.weight_pos r k).le (norm_nonneg _)) hrow
  exact (hh.tsum_le_tsum hrow hsm).trans_eq (tsum_mul_left)

theorem shift_real_force_cost : ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : ℝ → ℝ} {F : Strip.Seq} {rot ρ J : ℝ},
    0 < ρ → 0 ≤ J → J ≤ 1/2 → Mem ρ F → RealSeq F → F 0=0 →
    ContDiff ℝ ∞ u → Function.Periodic u 1 →
    (∀ n ≤ (24:ℕ), ∀ x, |iteratedDeriv n u x| ≤ J) →
    (∀ x : ℝ, value F (x+u x)=u (x+rot)+u (x-rot)-2*u x) →
    ∃ f : X, Jet.unpack r f=F ∧ ‖f‖ ≤ C*J := by
  obtain ⟨B,hB,hInv⟩ := bounded_inverse_lift_jets 24
  let K : ℝ := (24:ℕ).factorial*4*B^24
  refine ⟨forceSeriesMass*K,by unfold K; positivity [forceSeriesMass_nonneg],?_⟩
  intro u F rot ρ J hρ hJ hJ' hF hFR hF₀ hu huP huJ hFid
  have h' (x : ℝ) : |deriv u x| ≤ 1/2 := by
    simpa only [iteratedDeriv_one] using (huJ 1 (by decide) x).trans hJ'
  obtain ⟨e,he,_,_,heD⟩ := smooth_inverse_of_displacement hu huP h'
  have hE := hInv hu heD he (fun n hn x => (huJ n hn x).trans hJ')
  let R (x : ℝ) := u (x+rot)+u (x-rot)-2*u x
  have hUp : ContDiff ℝ ∞ (fun x => u (x+rot)) := hu.comp (contDiff_id.add contDiff_const)
  have hDn : ContDiff ℝ ∞ (fun x => u (x-rot)) := hu.comp (contDiff_id.sub contDiff_const)
  have hDouble : ContDiff ℝ ∞ (fun x => 2*u x) := contDiff_const.mul hu
  have hR : ContDiff ℝ ∞ R := (hUp.add hDn).sub hDouble
  have hEq : value F = R ∘ e := by
    funext x
    simpa only [Function.comp_apply,R,he] using hFid (e x)
  have hVal : ContDiff ℝ ∞ (value F) := hEq.symm ▸ hR.comp heD
  have hJet (n : ℕ) (hn : n ≤ 24) (x : ℝ) : |iteratedDeriv n R x| ≤ 4*J := by
    have hNat : (n:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (n:ℕ∞) ≤ ⊤ from le_top)
    have hSub : iteratedDeriv n R x =
        iteratedDeriv n (fun y => u (y+rot)+u (y-rot)) x-iteratedDeriv n (fun y => 2*u y) x := by
      simpa only [R,Pi.sub_def] using
        iteratedDeriv_sub (x:=x) ((hUp.add hDn).of_le hNat).contDiffAt (hDouble.of_le hNat).contDiffAt
    have hAdd : iteratedDeriv n (fun y => u (y+rot)+u (y-rot)) x =
        iteratedDeriv n (fun y => u (y+rot)) x+iteratedDeriv n (fun y => u (y-rot)) x := by
      simpa only [Pi.add_def] using
        iteratedDeriv_add (x:=x) (hUp.of_le hNat).contDiffAt (hDn.of_le hNat).contDiffAt
    rw [hSub,hAdd,iteratedDeriv_comp_add_const,iteratedDeriv_comp_sub_const,iteratedDeriv_const_mul_field]
    exact (abs_sub _ _).trans (by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      linarith only [abs_add_le (iteratedDeriv n u (x+rot)) (iteratedDeriv n u (x-rot)),
        huJ n hn x,huJ n hn (x+rot),huJ n hn (x-rot)])
  have hValJet (n : ℕ) (hn : n ≤ 24) (x : ℝ) : |iteratedDeriv n (value F) x| ≤ K*J := by
    rw [hEq]
    have hval := real_comp_jet_bound hR heD x (fun m hm => hJet m (hm.trans hn) (e x))
      (fun m hm hm' => hE m hm (hm'.trans hn) x)
    have hfac : (n.factorial:ℝ) ≤ ((24:ℕ).factorial:ℝ) := Nat.cast_le.mpr (Nat.factorial_le hn)
    have hpow := pow_le_pow_right₀ hB hn
    exact hval.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity)) hpow
      (by positivity) (by positivity)).trans_eq (by unfold K; ring))
  have hKJ : 0 ≤ K*J := by unfold K; positivity
  obtain ⟨f,hf,hcost,_⟩ := build_weighted_smooth_real_force (D:=1) hVal (value_periodic F)
    (by rw [hF.value_integral hρ.le hFR,hF₀,Complex.zero_re]) (by decide) hKJ hKJ
    (hValJet 8 (by decide)) (hValJet 24 le_rfl)
  have hFf : Mem 0 (Jet.unpack r f) := by
    unfold Mem Strip.mass
    simp only [weight,zero_mul,mul_zero,Real.exp_zero,one_mul]
    have hMem : Summable (fun k => Wiener.weight r k*‖Jet.unpack r f k‖) :=
      Wiener.mem_coeff (Wiener.weight_pos r) f.val
    exact hMem.of_nonneg_of_le (fun k => norm_nonneg (Jet.unpack r f k))
      (fun k => le_mul_of_one_le_left (norm_nonneg _) (Wiener.weight_ge_one (by norm_num [r]) k))
  refine ⟨f,hFf.eval_ext hF le_rfl hρ.le (fun x => ?_),?_⟩
  · rw [← (Jet.unpack_real r f).2.eval_real,← hFR.eval_real]
    exact congrArg Complex.ofReal (by simpa only [Nat.cast_one,one_mul,Shell.realForce,value] using hf x)
  · simpa only [Nat.cast_one,Real.one_rpow,one_mul,mul_assoc] using hcost

theorem shift_normalized_background {rot C t ρ : ℝ} (a : Assumptions rot 2 1 r 0)
    (reg : Shell.Regime rot 2 1 C r) (ht : 0 < t) (ht' : t ≤ Shell.small 2 C r)
    {u : Strip.Seq} (hρ : 0 ≤ ρ) (hu : Mem ρ u) (hur : RealSeq u) (hu₀ : u 0=0)
    (f : X) (hf : ‖f‖ ≤ t)
    (he : ∀ x : ℝ, value (Jet.unpack r f) (Strip.lift u x) =
      value u (x+rot)+value u (x-rot)-2*value u x)
    {M : ℕ} (w : Window rot M) (x : ℝ) :
    |Shell.realLift (axis rot r 0 (proj M f)) x-Strip.lift u x| ≤
      Window.stripFactor r 0 1*((128*Real.pi)^2+1)*‖f-proj M f‖ := by
  have hsol := hu.lift_solution hρ hur hu₀ he
  have hS := History.Loud.full_axis a reg (hf.trans ht')
  have hUniq := LiftSolution.unique a.irr (Shell.axis_solution hS (Jet.unpack_real _ _).2)
    (Shell.axis_increasing hS).1 hsol
  have hdis := @displacement_sup_of_norm rot (proj M f) f x
  rw [← hUniq,norm_sub_rev] at hdis
  refine hdis.trans ((window_actual_tail a reg w ht ht' f hf).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (preliminary_eps_uniform a w) (Window.stripFactor_pos a).le) (norm_nonneg _)

end KAM.Supplement
