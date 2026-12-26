import KAM.III.PairLoudStationaryError
import KAM.III.PairLoudCellAverage
import KAM.III.PairLoudMasks

noncomputable section
namespace KAM.III.History.LoudPhase
open MeasureTheory Finset KAM.II.Packet

theorem quadratic_stationary_lower {R a D : ℝ} {A B B' : ℝ → ℂ} (hR : 1 ≤ R)
    (hA₀ : a ≤ ‖A 0‖)
    (hB : Integrable B) (hB' : Integrable B')
    (hder : ∀ x, HasDerivAt B (B' x) x) (hA : Integrable A)
    (he : ∀ x, A x-A 0*(Real.exp (-x^2):ℂ)=(x:ℂ)*B x)
    (hD : (∫ x, ‖B' x‖) ≤ D)
    (hlarge : 4*D ≤ a*Real.sqrt R) :
    a/(4*Real.sqrt R) ≤ ‖∫ x, A x*quadraticWave R x‖ := by
  let J := ∫ x, A x*quadraticWave R x
  let G := A 0*(∫ x, gaussianPhase R x)
  have hR' := zero_lt_one.trans_le hR
  have hS : 0 < Real.sqrt R := Real.sqrt_pos.2 hR'
  have hRS : Real.sqrt R ^2=R := Real.sq_sqrt hR'.le
  have hE : ‖J-G‖ ≤ a/(4*Real.sqrt R) := by
    have hw : 0 < unitSlope := zero_lt_one.trans_le Positive.unitSlope_one
    have hh := quadratic_stationary_error hR' hB hB' hder hA he
    change ‖J-G‖ ≤ (∫ x, ‖B' x‖)/(unitSlope*R) at hh
    refine hh.trans ((div_le_div_of_nonneg_right hD (mul_nonneg hw.le hR'.le)).trans ?_)
    have hD' : 0 ≤ D := (integral_nonneg fun _ => norm_nonneg _).trans hD
    calc
      D/(unitSlope*R) ≤ D/R :=
        div_le_div_of_nonneg_left hD' hR' (by simpa using mul_le_mul_of_nonneg_right Positive.unitSlope_one hR'.le)
      _ ≤ a/(4*Real.sqrt R) := by
        apply (div_le_div_iff₀ hR' (by positivity)).mpr
        have hr : D ≤ a*Real.sqrt R/4 := by linarith only [hlarge]
        have hh := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 4*Real.sqrt R)
        nlinarith only [hh,hRS,congrArg (a*·) hRS]
  have hG : a/(2*Real.sqrt R) ≤ ‖G‖ := by
    unfold G
    rw [norm_mul,show a/(2*Real.sqrt R)=a*((1/2:ℝ)/Real.sqrt R) by ring]
    exact mul_le_mul hA₀ (gaussianPhase_lower hR) (by positivity) (norm_nonneg _)
  have ht := norm_sub_le J (J-G)
  rw [show J-(J-G)=G by ring] at ht
  linarith only [ht,hG,hE,show a/(2*Real.sqrt R)=2*(a/(4*Real.sqrt R)) by ring]

/-- Summing the stationary rows precedes the choice of one background. -/
theorem stationary_choose_lift {ι : Type*} (S : Finset ι) (f : Fin 4 → ι → ℂ)
    {R a : ℝ} (hR : 0 < R) (_ha : 0 ≤ a)
    (hrows : ∀ i ∈ S, a/Real.sqrt R ≤ ‖f 0 i-f 1 i-f 2 i+f 3 i‖) :
    ∃ v : Fin 4, (S.card:ℝ)*a/(4*Real.sqrt R) ≤ ∑ i ∈ S, ‖f v i‖ := by
  have hs := sum_le_sum hrows
  rw [sum_const,nsmul_eq_mul] at hs
  obtain ⟨v,hv⟩ := choose_one S f hs
  exact ⟨v,(show (S.card:ℝ)*a/(4*Real.sqrt R) = (S.card:ℝ)*(a/Real.sqrt R)/4 by
    field_simp).trans_le hv⟩

end KAM.III.History.LoudPhase
