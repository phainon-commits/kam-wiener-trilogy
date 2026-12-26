import KAM.III.PairLoudOuterShapes

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter Set

theorem fixed_periodic_profile {d n : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ n f)
    (hp : ∀ x (k : Fin d → ℤ), f (x+(fun j => (k j:ℝ)))=f x) :
    ∃ C : ℝ, 1 ≤ C ∧ IteratedBudget n C f := by
  have hC : ContDiff ℝ n (fun z : ℝ × (Fin d → ℝ) => f z.2) := hf.comp contDiff_snd
  obtain ⟨C,hC₁,H⟩ := periodic_iterated_budget (isCompact_singleton (x:=(0:ℝ))) hC
    (fun _ _ x k => hp x k)
  exact ⟨C,hC₁,H 0 (Set.mem_singleton 0)⟩

theorem innerMask_budget (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q ∈ Icc (0:ℝ) 1,
      IteratedBudget n C (fun x : Angles => chartMask (shapedY q x)*fastMask (x 3)) := by
  apply periodic_iterated_budget (f:=fun z : ℝ×Angles =>
    chartMask (shapedY z.1 z.2)*fastMask (z.2 3)) isCompact_Icc
  · have hD : ContDiff ℝ n (fun z : ℝ×Angles => z.2 1) :=
      (ContinuousLinearMap.proj (1:Fin 4) : Angles →L[ℝ] ℝ).contDiff.comp contDiff_snd
    have hE : ContDiff ℝ n (fun z : ℝ×Angles => z.2 2) :=
      (ContinuousLinearMap.proj (2:Fin 4) : Angles →L[ℝ] ℝ).contDiff.comp contDiff_snd
    have hU : ContDiff ℝ n (fun z : ℝ×Angles => z.2 3) :=
      (ContinuousLinearMap.proj (3:Fin 4) : Angles →L[ℝ] ℝ).contDiff.comp contDiff_snd
    unfold shapedY
    exact (chartMask_contDiff.comp (hE.add (contDiff_fst.mul ((chartPower_contDiff 1).comp hD)))).mul
      (fastMask_contDiff.comp hU)
  · intro q _ x k
    dsimp only
    rw [shapedY_int]
    simp only [Pi.add_apply,fastMask_int,chartMask_int]

theorem outerMask_budget (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ IteratedBudget n C (fun x : Angles => chartMask (x 1)*chartMask (x 0)) := by
  apply fixed_periodic_profile
  · exact (chartMask_contDiff.comp (ContinuousLinearMap.proj (1:Fin 4) : Angles →L[ℝ] ℝ).contDiff).mul
      (chartMask_contDiff.comp (ContinuousLinearMap.proj (0:Fin 4) : Angles →L[ℝ] ℝ).contDiff)
  · intro x k
    simp only [Pi.add_apply,chartMask_int]

namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def βY (i : ProfileIndex hw A) := (i.p.cells.mp:ℝ)/i.p.cells.m

theorem βY_range (i : ProfileIndex hw A) : βY i ∈ Icc (0:ℝ) 1 := by
  have hm : 0 < (i.p.cells.m:ℝ) := by exact_mod_cast i.p.cells.mpos
  refine ⟨div_nonneg ?_ hm.le,(div_le_one₀ hm).mpr ?_⟩
  · rw [i.lift.center]
    exact Nat.cast_nonneg _
  · rw [i.lift.center]
    let n := (blocks i.j).slow
    change ((coeff' n).curr:ℝ) ≤ (coeff n).curr
    rcases coeff_order n with he|he
    · exact Nat.cast_le.mpr he.1
    · change (blocks i.j).slow = 0 at he
      norm_num [n,he,coeff,coeff',ordinary]

theorem βm_range (i : ProfileIndex hw A) : (1:ℝ)/i.p.cells.m ∈ Icc (0:ℝ) 1 := by
  have hm : (1:ℝ) ≤ i.p.cells.m := by exact_mod_cast Int.add_one_le_of_lt i.p.cells.mpos
  exact ⟨by positivity [zero_lt_one.trans_le hm],(div_le_one₀ (zero_lt_one.trans_le hm)).mpr hm⟩

def profileS (i : ProfileIndex hw A) (x : Angles) :=
  (-(i.p.tune.m)^2/i.p.tune.L)*shapedS (i.βY,1/(i.p.cells.m:ℝ)) x

def profileInnerMask (i : ProfileIndex hw A) (k : ℝ) (x : Angles) :=
  k*i.p.switch/i.p.tune.L*(chartMask (shapedY i.βY x)*fastMask (x 3))

def profileOuterMask (i : ProfileIndex hw A) (k : ℝ) (x : Angles) :=
  k*i.p.switch/i.p.tune.L*(chartMask (x 1)*chartMask (x 0))

theorem innerS_power : Jets (profileS : ProfileIndex hw A → Angles → ℝ) innerMask.height := by
  have h : Jets (fun i : ProfileIndex hw A => shapedS (i.βY,1/(i.p.cells.m:ℝ))) 0 := by
    intro n
    obtain ⟨C,hC,h⟩ := shapedS_budget n
    exact ⟨C,zero_le_one.trans hC,Eventually.of_forall fun i => by
      simpa only [Real.rpow_zero,mul_one] using h _ ⟨i.βY_range,i.βm_range⟩⟩
  change Jets (fun i x => (-(i.p.tune.m)^2/i.p.tune.L)*shapedS (i.βY,1/(i.p.cells.m:ℝ)) x) _
  simpa only [smul_eq_mul,add_zero] using h.const_smul pos scalar_inner_cube

theorem switch_power (k : ℝ) : Scalar (fun i : ProfileIndex hw A => k*i.p.switch/i.p.tune.L) (-lengthPower) := by
  have h := (ScalarPower.constant (l:=scales hw A) (U:=u) (k*(1/100:ℝ))).mul pos inverse_L_power
  have he (i : ProfileIndex hw A) : k*i.p.switch/i.p.tune.L=k*(1/100:ℝ)*i.p.tune.L⁻¹ := by
    rw [i.lift.switch,div_eq_mul_inv]
  rw [funext he]
  simpa only [zero_add] using h

theorem inner_mask_power (k : ℝ) :
    Jets (fun i : ProfileIndex hw A => i.profileInnerMask k) (-lengthPower) := by
  have h : Jets (fun (i : ProfileIndex hw A) (x : Angles) =>
      chartMask (shapedY i.βY x)*fastMask (x 3)) 0 := by
    intro n
    obtain ⟨C,hC,h⟩ := innerMask_budget n
    exact ⟨C,zero_le_one.trans hC,Eventually.of_forall fun i => by
      simpa only [Real.rpow_zero,mul_one] using h _ i.βY_range⟩
  unfold profileInnerMask
  simpa only [smul_eq_mul,add_zero] using h.const_smul pos (switch_power k)

theorem outer_mask_power (k : ℝ) :
    Jets (fun i : ProfileIndex hw A => i.profileOuterMask k) (-lengthPower) := by
  have h : Jets (fun (_i : ProfileIndex hw A) (x : Angles) => chartMask (x 1)*chartMask (x 0)) 0 := by
    intro n
    obtain ⟨C,hC,h⟩ := outerMask_budget n
    exact ⟨C,zero_le_one.trans hC,Eventually.of_forall fun _ => by
      simpa only [Real.rpow_zero,mul_one] using h⟩
  unfold profileOuterMask
  simpa only [smul_eq_mul,add_zero] using h.const_smul pos (switch_power k)

end ProfileIndex
end KAM.III.History.LoudPhase
