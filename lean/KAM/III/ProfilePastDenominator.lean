import KAM.III.ProfileTestPrefix
import KAM.III.ProfileLateRows
import KAM.III.FlowUniform

/-! An earlier ordinary convergent at scale P^.281 for the negative shift. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.II Filter

theorem realization_past_denominator {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) :
    ∀ᶠ j in atTop, ∃ i : ℕ,
      h.index j+2 ≤ i ∧ i < h.index (j+1) ∧
      (h.P (j+1):ℝ)^(0.281:ℝ)/4 ≤ (CF.den hw i:ℝ) ∧
      (CF.den hw i:ℝ) ≤ (h.P (j+1):ℝ)^(0.281:ℝ) ∧
      |(CF.den hw i:ℝ)*ω-CF.num hw i| ≤ 1/(CF.den hw i:ℝ) := by
  have hT := Flow.next_top h
  have h₁ := (tendsto_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.281)).comp hT) 2)
  have h₂ := (tendsto_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.219)).comp hT) 3)
  have h₃ := hT.eventually (eventually_ge_atTop (1:ℝ))
  filter_upwards [h₁,h₂,h₃] with j h₁ h₂ h₃
  let P : ℝ := h.P (j+1)
  let X := P^(0.281:ℝ)
  let N := ⌊X⌋₊
  have hp : 0 < P := zero_lt_one.trans_le h₃
  have hX : 2 ≤ X := h₁
  have hX₀ : 0 ≤ X := by positivity
  have hNF : (N:ℝ) ≤ X := Nat.floor_le hX₀
  have hNF' : X < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have hN : 1 ≤ N := by
    exact_mod_cast (show (1:ℝ) ≤ (N:ℝ) by linarith)
  have hQV : (h.Q j:ℝ) ≤ X := (h.previous_Q j).trans
    (Real.rpow_le_rpow_of_exponent_le h₃ (by norm_num))
  have hQN : h.Q j ≤ N := (Nat.le_floor_iff hX₀).2 hQV
  have hXU : X < (h.U (j+1):ℝ) := by
    have hExp : X*P^(0.219:ℝ) = P^(1/2:ℝ) := by
      unfold X
      rw [← Real.rpow_add hp]
      norm_num
    have H := mul_le_mul_of_nonneg_left h₂ hX₀
    change X*3 ≤ X*P^(0.219:ℝ) at H
    rw [hExp] at H
    have hU := (Slow.half_scale h (j+1)).2
    change P^(1/2:ℝ) ≤ 2*(h.U (j+1):ℝ) at hU
    linarith only [H,hU,hX]
  obtain ⟨i,hi,hi'⟩ := CF.bracket hw hN
  have hIl : h.index j+2 ≤ i := by
    by_contra! hh
    have H := den_mono hw (show i+1 ≤ h.index j+2 by omega)
    change CF.den hw (i+1) ≤ h.Q j at H
    omega
  have hIr : i < h.index (j+1) := by
    by_contra! hh
    have H : (CF.den hw (h.index (j+1)):ℝ) ≤ (CF.den hw i:ℝ) :=
      Nat.cast_le.mpr (den_mono hw hh)
    change (h.U (j+1):ℝ) ≤ _ at H
    exact hXU.not_ge (H.trans ((Nat.cast_le.mpr hi).trans hNF))
  have hOrd := h.ordinary_successor i (by omega) (sparse_ordinary_index h hIl hIr)
  have hlt : (N:ℝ) < (CF.den hw (i+1):ℝ) := Nat.cast_lt.mpr hi'
  have hQi : 0 < (CF.den hw i:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have he := History.PairError_left (CF.pair hw i)
  refine ⟨i,hIl,hIr,?_,(Nat.cast_le.mpr hi).trans hNF,?_⟩
  · change X/4 ≤ (CF.den hw i:ℝ)
    linarith only [hNF',hX,hlt,hOrd]
  · exact he.le.trans (div_le_div_of_nonneg_left zero_le_one hQi
      (Nat.cast_le.mpr (CF.pair hw i).hQ))

end KAM.III.Profile
