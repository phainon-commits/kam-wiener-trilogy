import KAM.Supplement.JumpLinear
import KAM.Supplement.RiskLimit

/-! Converting the normalized risk to the physical recovery scale and linear benchmark. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.II KAM.III KAM.III.Profile Filter
open scoped Topology

variable {ω : ℝ} {hw : Irrational ω} (h : WidePairs hw)

theorem normalized_rho_of_delay_at_most_one
    (hd : ∀ᶠ j in atTop, h.delayRatio j ≤ 1) :
    Tendsto (fun j => 4*Real.pi^2*rho ω r (cut (h.P j))/(h.Q j:ℝ)^(2-r))
      atTop (𝓝 W) := by
  have hW : 1 ≤ W := (by norm_num : (1:ℝ)≤6.85).trans peak_lower
  have hb := h.delayed_linear_comparison.add_const W
  rw [zero_add] at hb
  refine hb.congr' ?_
  filter_upwards [hd] with j hj
  rw [max_eq_left (hj.trans hW),sub_add_cancel]

theorem physical_scale_to_power :
    Tendsto (fun j => scale (h.P j) (h.Q j)/(h.P j:ℝ)^(-12953/2500:ℝ))
      atTop (𝓝 (1/(4*Real.pi^2))) := by
  have hPow : ContinuousAt (fun x : ℝ => x^(2-r)) 1 :=
    Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
  have hs : Tendsto (fun j => ((h.Q j:ℝ)/(h.P j:ℝ)^(1.72:ℝ))^(2-r)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Real.one_rpow] using hPow.tendsto.comp h.sparse_Q_scale
  refine (hs.div_const (4*Real.pi^2)).congr fun j => ?_
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  have hp : 0 < P := Nat.cast_pos.mpr (WidePairs.den_pos hw _)
  have hq : 0 < Q := Nat.cast_pos.mpr (WidePairs.den_pos hw _)
  have ht : 0 < rad (h.P j) := by exact Real.rpow_pos_of_pos hp _
  have hPower : P^(-12953/2500:ℝ)=rad (h.P j)*P^(-5.1772:ℝ) := by
    unfold rad crossoverT
    change P^(-12953/2500:ℝ) = P^(-0.004:ℝ)*P^(-5.1772:ℝ)
    rw [← Real.rpow_add hp]
    norm_num
  change (Q/P^(1.72:ℝ))^(2-r)/(4*Real.pi^2) =
    (rad (h.P j)*Q^(2-r)/(4*Real.pi^2))/P^(-12953/2500:ℝ)
  rw [← normalized_outer_scale hp hq,hPower]
  field_simp [Real.pi_ne_zero,ht.ne', (Real.rpow_pos_of_pos hp (-5.1772:ℝ)).ne']

theorem physical_power_limits_of_risk
    (hk : riskLimit ω h.P h.Q (fun _ _ => True) Profile.K) :
    Tendsto (fun j => actualJ ω r 0 (cut (h.P j)) (fun _ => True) (rad (h.P j)) /
        (h.P j:ℝ)^(-12953/2500:ℝ)) atTop (𝓝 (Profile.K/(4*Real.pi^2))) ∧
    Tendsto (fun j => actualB ω r 0 (cut (h.P j)) (fun _ => True) (rad (h.P j)) /
        (h.P j:ℝ)^(-12953/2500:ℝ)) atTop (𝓝 (Profile.K/(4*Real.pi^2))) := by
  have transfer (f : ℕ → ℝ)
      (hf : Tendsto (fun j => f j/scale (h.P j) (h.Q j)) atTop (𝓝 Profile.K)) :
      Tendsto (fun j => f j/(h.P j:ℝ)^(-12953/2500:ℝ))
        atTop (𝓝 (Profile.K/(4*Real.pi^2))) := by
    have hProd := hf.mul (physical_scale_to_power h)
    rw [← div_eq_mul_one_div] at hProd
    refine hProd.congr fun j => ?_
    have hP : 0 < h.P j := WidePairs.den_pos hw _
    have hQ : 0 < h.Q j := WidePairs.den_pos hw _
    rw [← mul_div_assoc,div_mul_cancel₀ _ (scale_pos hP hQ).ne']
  exact ⟨transfer _ hk.1, transfer _ hk.2⟩

theorem physical_power_equivalences_of_risk
    (hk : riskLimit ω h.P h.Q (fun _ _ => True) Profile.K) :
    Tendsto (fun j => actualJ ω r 0 (cut (h.P j)) (fun _ => True) (rad (h.P j)) /
        ((Profile.K/(4*Real.pi^2))*(h.P j:ℝ)^(-12953/2500:ℝ))) atTop (𝓝 1) ∧
    Tendsto (fun j => actualB ω r 0 (cut (h.P j)) (fun _ => True) (rad (h.P j)) /
        ((Profile.K/(4*Real.pi^2))*(h.P j:ℝ)^(-12953/2500:ℝ))) atTop (𝓝 1) := by
  let C := Profile.K/(4*Real.pi^2)
  have hW : 0 < W := (by norm_num : (0:ℝ)<6.85).trans_le peak_lower
  have hK : W ≤ Profile.K := by simpa only [B_zero,W] using B_le_K 1 Phase.zero
  have hC : 0 < C := div_pos (hW.trans_le hK) (by positivity)
  obtain ⟨hJ,hB⟩ := physical_power_limits_of_risk h hk
  have transfer (f : ℕ → ℝ)
      (hf : Tendsto (fun j => f j/(h.P j:ℝ)^(-12953/2500:ℝ)) atTop (𝓝 C)) :
      Tendsto (fun j => f j/(C*(h.P j:ℝ)^(-12953/2500:ℝ))) atTop (𝓝 1) := by
    have hDiv := hf.div_const C
    rw [div_self hC.ne'] at hDiv
    exact hDiv.congr fun j => by rw [div_div,mul_comm C]
  exact ⟨transfer _ hJ,transfer _ hB⟩

theorem physical_ratio_of_risk
    (hk : riskLimit ω h.P h.Q (fun _ _ => True) Profile.K)
    (hρ : Tendsto (fun j => 4*Real.pi^2*rho ω r (cut (h.P j))/(h.Q j:ℝ)^(2-r))
      atTop (𝓝 W)) :
    Tendsto (fun j => actualJ ω r 0 (cut (h.P j)) (fun _ => True) (rad (h.P j)) /
        (rad (h.P j)*rho ω r (cut (h.P j)))) atTop (𝓝 (Profile.K/W)) := by
  have hW : 0 < W := (by norm_num : (0:ℝ)<6.85).trans_le peak_lower
  refine (hk.1.div hρ hW.ne').congr fun j => ?_
  let Q : ℝ := h.Q j
  let R := rho ω r (cut (h.P j))
  let t := rad (h.P j)
  let J := actualJ ω r 0 (cut (h.P j)) (fun _ => True) t
  have hq : 0 < Q := Nat.cast_pos.mpr (WidePairs.den_pos hw _)
  have ht : 0 < t := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (WidePairs.den_pos hw _)) _
  change (J/(t*Q^(2-r)/(4*Real.pi^2)))/(4*Real.pi^2*R/Q^(2-r)) = J/(t*R)
  by_cases hR : R = 0
  · simp [hR]
  · field_simp [Real.pi_ne_zero,hR,ht.ne',(Real.rpow_pos_of_pos hq _).ne']

theorem physical_ratio_of_delay_at_most_one
    (hk : riskLimit ω h.P h.Q (fun _ _ => True) Profile.K)
    (hd : ∀ᶠ j in atTop, h.delayRatio j ≤ 1) :
    Tendsto (fun j => actualJ ω r 0 (cut (h.P j)) (fun _ => True) (rad (h.P j)) /
        (rad (h.P j)*rho ω r (cut (h.P j)))) atTop (𝓝 (Profile.K/W)) :=
  physical_ratio_of_risk h hk (normalized_rho_of_delay_at_most_one h hd)

end KAM.Supplement
