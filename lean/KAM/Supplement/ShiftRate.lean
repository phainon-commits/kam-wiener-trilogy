import KAM.Supplement.ShiftGeometry

/-! Error bounds uniform in all band offsets once the physical radius is fixed. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III KAM.III.Profile Filter
open scoped Topology

def shiftSourceConstant (p : Phase) : ℝ := Real.exp (4*Real.pi)*(16*Real.pi)*p.cost

theorem shiftSourceConstant_nonneg (p : Phase) : 0 ≤ shiftSourceConstant p := by
  unfold shiftSourceConstant
  positivity [p.cost_nonneg]

theorem shiftSourceConstant_eq {Q : ℝ} (hQ : 0 < Q) (p : Phase) :
    (Real.exp (4*Real.pi)*(2*Real.pi)/(Q/2)^3)*p.cost = shiftSourceConstant p/Q^3 := by
  unfold shiftSourceConstant
  field_simp [hQ.ne']
  ring

theorem shift_error_envelope {P Q L t E ε : ℝ} (hQ : 0 < Q) (hL : Q/2 ≤ L) (hL' : L ≤ 2*Q)
    (hP : 0 ≤ P) (ht : 0 ≤ t) (hE : 0 ≤ E) (_hε : 0 ≤ ε) (p : Phase) (d : ℕ) {K : ℝ}
    (hK : 0 ≤ K) :
    let M := (Real.exp (4*Real.pi)*(2*Real.pi)/(Q/2)^3)*p.cost
    let inv := testInverseConstant*Q
    let U := testInverseConstant^2*shiftSourceConstant p
    let V := shiftDampConstant*shiftSourceConstant p
    let η := P*(E+120*inv^2*M)+P/(4*L)
    let η' := P*E+(120*U+1/2)*(P/Q)
    2*Real.pi*L*(E+1960*inv^2*M*(K*t)+
      shiftDampConstant*Q^2*Real.sqrt (4*M*(M*(2*Real.pi*(d:ℝ)*η+4*ε)))) ≤
    4*Real.pi*(Q*E+1960*U*(K*t)+V*Real.sqrt (4*(2*Real.pi*(d:ℝ)*η'+4*ε))) := by
  let M := (Real.exp (4*Real.pi)*(2*Real.pi)/(Q/2)^3)*p.cost
  let inv := testInverseConstant*Q
  let U := testInverseConstant^2*shiftSourceConstant p
  let V := shiftDampConstant*shiftSourceConstant p
  let η := P*(E+120*inv^2*M)+P/(4*L)
  let η' := P*E+(120*U+1/2)*(P/Q)
  have hL₀ : 0 < L := (half_pos hQ).trans_le hL
  have hU : 0 ≤ U := by unfold U; positivity [shiftSourceConstant_nonneg p]
  have hDamp : 0 ≤ shiftDampConstant := by unfold shiftDampConstant Sharp.peakFactor; positivity [spacingConstant_pos.le,Sharp.decayFactor_pos.le]
  have hV : 0 ≤ V := mul_nonneg hDamp (shiftSourceConstant_nonneg p)
  have hM : 0 ≤ M := by unfold M; positivity [p.cost_nonneg]
  have hη : 0 ≤ η := by unfold η; positivity
  have hEq : inv^2*M = U/Q := by unfold inv U M; rw [shiftSourceConstant_eq hQ]; field_simp [hQ.ne']
  have hη' : η ≤ η' := by
    have hDiv : P/(4*L) ≤ P/(2*Q) := div_le_div_of_nonneg_left hP (by positivity) (by linarith only [hL])
    unfold η η'
    rw [mul_assoc (120:ℝ),hEq]
    linarith only [hDiv,show P*(E+120*(U/Q))+P/(2*Q)=P*E+(120*U+1/2)*(P/Q) by ring]
  have hRsq : Real.sqrt (4*M*(M*(2*Real.pi*(d:ℝ)*η+4*ε))) =
      M*Real.sqrt (4*(2*Real.pi*(d:ℝ)*η+4*ε)) := by
    rw [show 4*M*(M*(2*Real.pi*(d:ℝ)*η+4*ε))=M^2*(4*(2*Real.pi*(d:ℝ)*η+4*ε)) by ring,
      Real.sqrt_mul (sq_nonneg M),Real.sqrt_sq hM]
  have hSqrt := Real.sqrt_le_sqrt (show 4*(2*Real.pi*(d:ℝ)*η+4*ε) ≤ 4*(2*Real.pi*(d:ℝ)*η'+4*ε) by
    linarith only [mul_le_mul_of_nonneg_left hη' (show 0 ≤ 2*Real.pi*(d:ℝ) by positivity)])
  change 2*Real.pi*L*(E+1960*inv^2*M*(K*t)+
      shiftDampConstant*Q^2*Real.sqrt (4*M*(M*(2*Real.pi*(d:ℝ)*η+4*ε)))) ≤ _
  rw [hRsq,mul_assoc (1960:ℝ) (inv^2) M,hEq]
  have hπ : 2*Real.pi*L ≤ 4*Real.pi*Q := by
    linarith only [mul_le_mul_of_nonneg_left hL' (show 0 ≤ 2*Real.pi by positivity)]
  refine (mul_le_mul_of_nonneg_right hπ (by positivity)).trans ?_
  have hMpow : Q^3*M=shiftSourceConstant p := by
    unfold M
    rw [shiftSourceConstant_eq hQ]
    field_simp [hQ.ne']
  calc
    _ = 4*Real.pi*(Q*E+1960*U*(K*t)+V*Real.sqrt (4*(2*Real.pi*(d:ℝ)*η+4*ε))) := by
      unfold V
      rw [show 4*Real.pi*Q*(E+1960*(U/Q)*(K*t)+shiftDampConstant*Q^2*(M*√(4*(2*Real.pi*(d:ℝ)*η+4*ε)))) =
        4*Real.pi*(Q*E+1960*U*(K*t)+(shiftDampConstant*(Q^3*M))*√(4*(2*Real.pi*(d:ℝ)*η+4*ε))) by
          field_simp [hQ.ne'],hMpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSqrt hV)) (by positivity)

theorem shift_background_rates {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) {B : ℝ} (hB : 0 ≤ B) :
    let E (j : ℕ) := B*((h.P j:ℝ)^(-10:ℝ)+rad (h.P j)*(h.P j:ℝ)^(-4:ℝ))
    Tendsto (fun j => (h.Q j:ℝ)*E j) atTop (𝓝 0) ∧
      Tendsto (fun j => (h.P j:ℝ)*E j) atTop (𝓝 0) := by
  let E (j : ℕ) := B*((h.P j:ℝ)^(-10:ℝ)+rad (h.P j)*(h.P j:ℝ)^(-4:ℝ))
  have he₀ (j : ℕ) : 0 ≤ E j := by unfold E rad crossoverT; positivity
  have hBound (j : ℕ) : (h.Q j:ℝ)*E j ≤ (4*B)*(h.P j:ℝ)^(-2:ℝ) := by
    let P : ℝ := h.P j
    let Q : ℝ := h.Q j
    have hp : 0 < P := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
    have hp₁ : 1 ≤ P := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
    have ht : rad (h.P j) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp₁ (by norm_num)
    have hq : Q ≤ 2*P^(1.72:ℝ) := (h.Q_bounds j).2
    have he : E j ≤ (2*B)*P^(-4:ℝ) := by
      have h₁ := Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num : (-10:ℝ)≤ -4)
      have h₂ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le (-4:ℝ)) ht
      unfold E
      exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hB).trans_eq (by ring)
    change Q*E j ≤ _
    refine (mul_le_mul hq he (he₀ j) (by positivity)).trans ?_
    change (2*P^(1.72:ℝ))*((2*B)*P^(-4:ℝ)) ≤ 4*B*P^(-2:ℝ)
    rw [show (2*P^(1.72:ℝ))*((2*B)*P^(-4:ℝ))=(4*B)*(P^(1.72:ℝ)*P^(-4:ℝ)) by ring,
      ← Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num)) (by positivity)
  have hl := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp (Flow.p_top h)).const_mul (4*B)
  rw [mul_zero] at hl
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun j => by positivity [he₀ j]) hBound,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun j => by positivity [he₀ j])
    (fun j => (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (den_mono hw (Nat.le_succ _))) (he₀ j)).trans (hBound j))

end KAM.Supplement
