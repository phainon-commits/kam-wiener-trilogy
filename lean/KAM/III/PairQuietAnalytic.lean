import KAM.III.PairQuietActual
import KAM.III.FlowLink

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II KAM.III.Slow KAM.III.High KAM.III.Relative
open Wiener (X proj)

theorem Realization.quiet_anchor {ω C : ℝ} {hw : Irrational ω}
    (h : Realization hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hq : (blocks j).loud=false) {K : ℕ} {f : X} (hK : 0 < K)
    (hK' : (K:ℝ) ≤ H (blocks j).P.curr) (hf : ‖f‖ ≤ Shell.small 2 C r) :
    Flow.Anchor ω (Jet.unpack r (proj K f)) (Relative.prefixLift ω f K) (Flow.radius K)
      (Slow.constant 2*((blocks j).P.curr:ℝ)^(0.0484:ℝ)*‖f‖)
      (Slow.constant 3*((blocks j).P.curr:ℝ)^(0.14:ℝ)*‖f‖) := by
  have hu := Relative.prefix_solution reg hw hf hK
  have hR : 8*Flow.radius K = Slow.width K := by unfold Flow.radius; ring
  have hW : 8*Flow.radius K ≤ (1/32:ℝ)/K := by
    rw [hR]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have h₂ := h.quiet_moment j hq reg hf hK' (m:=2) (δ:=0.0484)
    (by simpa only [Nat.cast_ofNat] using Slow.budget_two) (.inr (by norm_num))
  have h₃ := h.quiet_moment j hq reg hf hK' (m:=3) (δ:=0.14)
    (by simpa only [Nat.cast_ofNat] using Slow.budget_three) (.inr (by norm_num))
  rw [← hR] at h₂ h₃
  refine ⟨Flow.radius_pos hK,(hu.mem.restrict hW).1,
    (hu.deriv.restrict hW).1,(hu.deriv.restrict hW).2.trans hu.small,h₂.1,h₂.2,h₃.1,h₃.2,?_⟩
  intro z hz
  exact hu.exact_eq z (le_trans hz (by linarith only [hW,Flow.radius_pos hK]))

theorem quiet_path {ω C : ℝ} {hw : Irrational ω} (reg : Shell.Regime ω 2 1 C r)
    {K L : ℕ} {f : X} {ξ : Seq} (hk : 0 < K) (hl : K ≤ L)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hg : proj L f=f)
    (ha : Good ω f K L ξ) (hb : size (Slow.width L) ξ ≤ Flow.radius K) :
    Flow.Path ω (Jet.unpack r (proj K f)) (Relative.prefixLift ω f K) ξ
      (axis ω r 0 f) (Flow.radius L) (Flow.radius K) (Flow.highEval ω K f) := by
  have hL := hk.trans_le hl
  have hb' := ha.mem.restrict ((le_add_of_nonneg_right (Flow.radius_pos hL).le).trans (Flow.radius_le hL))
  have hc := ha.eqn
  unfold Relative.prefixLift at hc
  rw [hg] at hc
  refine ⟨⟨(Flow.radius_pos hL).le,Flow.radius_anti hk hl,hb'.1,hb'.2.trans hb⟩,hc,?_⟩
  have hv := (finite_prefix reg hw le_rfl hL hf hg).1
  intro z hz
  have hr := lt_of_le_of_lt hz (Flow.radius_gap hL)
  have hh : Newton.lift (axis ω r 0 f) z ∈ Newton.tube (1/(L:ℝ)) := by
    refine (Shell.real_height hv (Jet.unpack_real _ _).2 hr).trans ?_
    have he : (1/32:ℝ)/L=(1/32)*(1/(L:ℝ)) := by ring
    linarith only [hr,he,show 0 < 1/(L:ℝ) by positivity]
  have he := hv.exact_eq z hr.le
  have h₀ := (force_of_proj r hg).1 (1/L)
  have h₁ := (force_of_proj r (Wiener.proj_idem K f)).1 (1/L)
  rw [Flow.highEval,map_sub,h₀.eval_sub h₁ hh]
  unfold KAM.I.Flux.defect at he ⊢
  linear_combination he

theorem Realization.quiet_actual_paths {ω C : ℝ} {hw : Irrational ω}
    (h : Realization hw) (reg : Shell.Regime ω 2 1 C r) {j K L : ℕ}
    (hK : K=⌊H (blocks j).P.curr⌋₊) (hKL : K ≤ L) (hL : (L:ℝ) ≤ M (blocks j).P.curr)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hg : proj L f=f)
    (hb : 2*costD 0*(8*‖f‖) ≤ 1/512) :
    ∃ ξ, Good ω f K L ξ ∧ size (Slow.width L) ξ ≤
      2*costD 0*((blocks j).P.curr:ℝ)^2*High.gamma (blocks j).P.curr ‖f‖ ∧
      Flow.Path ω (Jet.unpack r (proj K f)) (Relative.prefixLift ω f K) ξ
        (axis ω r 0 f) (Flow.radius L) (Flow.radius K) (Flow.highEval ω K f) := by
  have hp : 1 ≤ ((blocks j).P.curr:ℝ) := Nat.one_le_cast.mpr
    ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hk := hK.symm ▸ (natural_split hp).1
  have hHu : (K:ℝ) ≤ H (blocks j).P.curr := by rw [hK]; exact Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hp) _)
  have hC := costD_pos 0
  have hs : 2*costD 0*‖f‖ ≤ 1/512 := by nlinarith only [hb,mul_nonneg hC.le (norm_nonneg f)]
  obtain ⟨ξ,hξ,hbξ⟩ := h.good_prefix reg j hf hs hK hKL hL
  have hb' := Relative.spare hp (show 0 ≤ 8*‖f‖ by positivity) hb hk hHu
  have ha : size (Slow.width L) ξ ≤ Flow.radius K := by
    unfold Flow.radius
    rw [le_div_iff₀ (by norm_num)]
    unfold High.gamma at hb' hbξ
    linarith only [hb',hbξ]
  refine ⟨ξ,hξ,hbξ.trans_eq (by ring),quiet_path (hw:=hw) reg hk hKL hf hg hξ ha⟩

end KAM.III.History
