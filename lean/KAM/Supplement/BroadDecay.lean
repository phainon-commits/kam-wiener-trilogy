import KAM.Supplement.BroadPhysical
import KAM.Supplement.ColumnDecay

/-! Uniform vanishing of all three column remainders. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}

open KAM.III.Profile KAM.III.Sharp
variable {p q : ℕ → ℕ} {A C : ℝ}

theorem exposure_zero (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop) (H : ℝ) :
    Tendsto (fun j => H^2*rad (p j)) atTop (𝓝 0) := by
  simpa using (radius_zero hp).const_mul (H^2)

theorem width_zeroR (H : ℝ) (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop) :
    Tendsto (fun j => widthCost (p j) (H^2*rad (p j))) atTop (𝓝 0) := by
  have hh := ((exposure_zero hp H).add
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.0005)).comp hp)).const_mul spanFactor
  rw [zero_add,mul_zero] at hh
  exact hh

theorem charge_zeroR (H : ℝ) (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop) :
    Tendsto (fun j => price (p j) (H^2*rad (p j))) atTop (𝓝 0) := by
  have hh := ((exposure_zero hp H).add
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.01)).comp hp)).const_mul pay
  rw [zero_add,mul_zero] at hh
  exact hh

theorem column_loss_zeroR (η H : ℝ) (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop) (A R : ℝ) :
    Tendsto (fun j => columnLossR η H (p j) A R) atTop (𝓝 0) := by
  have he := (tendsto_rpow_neg_atTop (by norm_num [c₀] : (0:ℝ)<c₀)).comp hp
  have hh :=
    ((width_zeroR H hp).const_mul (2000*R+H*farCost)).add
      (((exposure_zero hp H).add he).const_mul (lowCostR η A*R+H*middleCost+H*omitCost))
  rw [zero_add,mul_zero,mul_zero,zero_add] at hh
  exact hh

theorem physical_windowR {hw : Irrational ω} (h : ReadyPairs hw)
    (reg : Shell.Regime ω 2 h.γ C r) (hc : CentralThinR h) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ j in atTop, ColumnWindowR ω h.H (h.P j) (h.Q j) C A := by
  obtain ⟨t,A,ht,hA,hc⟩ := hc
  have hp := h.p_top
  have hr := radius_zero hp
  have hs := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.01)).comp hp
  refine ⟨A,hA.le,?_⟩
  filter_upwards [hc,h.crossover_bracket,hp.eventually (eventually_ge_atTop 2),
    hr.eventually (eventually_le_nhds ht),
    hr.eventually (eventually_le_nhds (Shell.small_pos 2 reg.positive r)),
    (exposure_zero hp h.H).eventually (eventually_le_nhds zero_lt_one),
    hs.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/1024)),
    (charge_zeroR h.H hp).eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/40)),
    (width_zeroR h.H hp).eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/16))]
    with j hj hk h2 ht' hr' hr'' hτ hδ hw'
  have he : cut (h.P j)+1 = crossoverK (h.P j) :=
    Nat.sub_add_cancel ((ReadyPairs.den_pos hw (h.index j+1)).trans hk.1)
  exact ⟨h2,hk.1.trans_eq he.symm,he.le.trans hk.2,hr',hr'',hτ,hδ,hw',
    fun L hL hu f hf hnorm => hj L hL hu f hf (hnorm.trans ht')⟩


end KAM.Supplement
