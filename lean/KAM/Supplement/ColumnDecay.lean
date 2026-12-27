import KAM.Supplement.ColumnPhysical
import KAM.III.CentralBase

/-! The common error vanishes and the geometric window holds at late pairs. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile KAM.III.Sharp

variable {p q : ℕ → ℕ} {A C : ℝ}

theorem radius_zero (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop) :
    Tendsto (fun j => rad (p j)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.004)).comp hp

theorem width_zero (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop) :
    Tendsto (fun j => widthCost (p j) (rad (p j))) atTop (𝓝 0) := by
  have hh := ((radius_zero hp).add
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.0005)).comp hp)).const_mul spanFactor
  rw [zero_add,mul_zero] at hh
  exact hh

theorem charge_zero (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop) :
    Tendsto (fun j => price (p j) (rad (p j))) atTop (𝓝 0) := by
  have hh := ((radius_zero hp).add
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.01)).comp hp)).const_mul pay
  rw [zero_add,mul_zero] at hh
  exact hh

theorem column_loss_zero (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop) (A R : ℝ) :
    Tendsto (fun j => columnLoss (p j) A R) atTop (𝓝 0) := by
  have he := (tendsto_rpow_neg_atTop (by norm_num [c₀] : (0:ℝ)<c₀)).comp hp
  have hh :=
    ((width_zero hp).const_mul (2000*R+farCost)).add
      (((radius_zero hp).add he).const_mul (lowCost A*R+middleCost+omitCost))
  rw [zero_add,mul_zero,mul_zero,zero_add] at hh
  exact hh

theorem clip_cost_zero (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (hq : Tendsto (fun j => (q j:ℝ)) atTop atTop) (R : ℝ) :
    Tendsto (fun j => clipCost (p j) (q j) R) atTop (𝓝 0) := by
  have hd := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2.01)).comp hq
  have hc : Tendsto (fun j => (Profile.mass*R/π) * (rad (p j) * (q j:ℝ)^(-2.01:ℝ)))
      atTop (𝓝 0) := by
    simpa using ((radius_zero hp).mul hd).const_mul (Profile.mass*R/π)
  refine hc.congr' ?_
  filter_upwards [hq.eventually_gt_atTop 0] with j hj
  unfold clipCost scale
  have hr : (q j:ℝ)^(-2.01:ℝ) = (q j:ℝ)*(q j:ℝ)^(2-r) := by
    rw [show (-2.01:ℝ)=1+(2-r) by norm_num [r],Real.rpow_add hj,Real.rpow_one]
  rw [hr]
  field_simp
  ring

theorem physical_window {hw : Irrational ω} (h : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (hc : CentralThin h) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ j in atTop, ColumnWindow ω (h.P j) (h.Q j) C A := by
  obtain ⟨t,A,ht,hA,hc⟩ := hc
  have hp := Flow.p_top h
  have hr := radius_zero hp
  have hs := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.01)).comp hp
  refine ⟨A,hA.le,?_⟩
  filter_upwards [hc,crossover_bracket h,hp.eventually (eventually_ge_atTop 2),
    hr.eventually (eventually_le_nhds ht),
    hr.eventually (eventually_le_nhds (Shell.small_pos 2 reg.positive r)),
    hr.eventually (eventually_le_nhds zero_lt_one),
    hs.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/1024)),
    (charge_zero hp).eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/40)),
    (width_zero hp).eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/16))]
    with j hj hk h2 ht' hr' hr'' hτ hδ hw'
  have he : cut (h.P j)+1 = crossoverK (h.P j) :=
    Nat.sub_add_cancel ((SparsePairs.den_pos hw (h.index j+1)).trans hk.1)
  exact ⟨h2,hk.1.trans_eq he.symm,he.le.trans hk.2,hr',hr'',hτ,hδ,hw',
    fun L hL hu f hf hnorm => hj L hL hu f hf (hnorm.trans ht')⟩

end KAM.Supplement
