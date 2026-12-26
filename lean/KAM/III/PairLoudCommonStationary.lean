import KAM.III.PairLoudNormalStationary
import KAM.III.PairLoudMassRows

noncomputable section
namespace KAM.III.History.LoudPhase
open KAM.III.History.Loud MeasureTheory Finset Set KAM.II.Packet KAM.I.Strip

/-- All central rows use the same compact amplitude, translated to their respective stationary points. -/
theorem common_amplitude_rows {M a : ℝ} (ha : 0 < a) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 1 ≤ R₀ ∧ ∀ {A B U L P η : ℝ} {F : ℝ → ℂ}
        {rows : Fin 4 → ℤ → ℂ},
      0 ≤ A → A < B → B ≤ 1 → 0 < U → 0 < L → 0 < P → 0 < η → η < δ →
      Real.exp η ≤ 11/10 → R₀ ≤ L*η/U → 2 ≤ (L/P)*η*(B-A) →
      IteratedBudget 2 M F → (∀ x, F x ≠ 0 → x ∈ Icc (0:ℝ) 1) →
      (∀ x ∈ Icc A B, a ≤ ‖F x‖) →
      (∀ l : ℤ, rows 0 l-rows 1 l-rows 2 l+rows 3 l =
        ∫ y, F y*waveR (phase U L η P l y)) →
      ∃ S : Finset ℤ, ∃ i : Fin 4, (∀ l ∈ S, |(l:ℝ)*P-L| ≤ L/10) ∧
        (a/8)*(B-A)/8*(Real.sqrt (L*η*U)/P) ≤ ∑ l ∈ S, ‖rows i l‖ := by
  obtain ⟨δ,R₀,hδ,hR₀,hNormal⟩ := normal_stationary_uniform (M:=M) ha
  refine ⟨δ,R₀,hδ,hR₀,fun {A B U L P η F rows} hA hAB hB hU hL hP hη hηδ
    hExp hR hlarge hF hS hmag hrows => ?_⟩
  apply mass_from_curvature_rows (U:=U) (L:=L) (P:=P) (η:=η) hA hAB hB hU hL hP hη hExp hlarge (by positivity)
  intro l y₀ hy₀ hRoot
  have hy₀' : 0 ≤ y₀ ∧ y₀ ≤ 1 := ⟨hA.trans hy₀.1,hy₀.2.trans hB⟩
  let R := L*η/U*Real.exp (η*y₀)
  have hRpos : 0 < L*η/U := by positivity
  have hE₁ : 1 ≤ Real.exp (η*y₀) := by
    simpa only [Real.exp_zero] using Real.exp_monotone (mul_nonneg hη.le hy₀'.1)
  have hE₂ : Real.exp (η*y₀) ≤ 11/10 :=
    (Real.exp_monotone (by nlinarith only [mul_le_mul_of_nonneg_left hy₀'.2 hη.le])).trans hExp
  have hR' : R₀ ≤ R := hR.trans (le_mul_of_one_le_right hRpos.le hE₁)
  have hF' : IteratedBudget 2 M (fun d => F (d+y₀)) := hF.translate y₀
  have hS' (d : ℝ) (hd : F (d+y₀) ≠ 0) : |d| ≤ 1 := by
    have H := hS _ hd
    exact abs_le.mpr ⟨by linarith only [H.1,hy₀'.2],by linarith only [H.2,hy₀'.1]⟩
  have h0 : a ≤ ‖F (0+y₀)‖ := by rw [zero_add]; exact hmag y₀ hy₀
  have h := hNormal ((abs_of_pos hη).trans_lt hηδ) hR' hF' h0 hS'
  rw [hrows]
  have hphase (d : ℝ) : phase U L η P l (d+y₀) =
      phase U L η P l y₀+R*stationaryCoordinate η 0 d^2/2 := by
    rw [phase_stationary_normal hη.ne' l hRoot]
    unfold R stationaryCoordinate
    rw [show d+y₀-y₀=d by ring,sub_zero]
  have he : (∫ y, F y*waveR (phase U L η P l y)) =
      waveR (phase U L η P l y₀)*∫ d, F (d+y₀)*quadraticWave R (stationaryCoordinate η 0 d) := by
    rw [← integral_const_mul,← integral_add_right_eq_self (fun y => F y*waveR (phase U L η P l y)) y₀]
    apply integral_congr_ae
    apply ae_of_all
    intro d
    dsimp only
    rw [hphase,waveR,Complex.ofReal_add,wave_translate,quadraticWave]
    unfold waveR
    ring
  rw [he,norm_mul,waveR_norm,one_mul]
  apply le_trans _ h
  have hs₀ : 0 < Real.sqrt (L*η/U) := Real.sqrt_pos.mpr hRpos
  have hs' : Real.sqrt R ≤ (4/3:ℝ)*Real.sqrt (L*η/U) := by
    unfold R
    rw [Real.sqrt_mul hRpos.le,mul_comm (Real.sqrt (L*η/U))]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr ⟨by norm_num,hE₂.trans (by norm_num)⟩) hs₀.le
  have hs : 0 < Real.sqrt R := Real.sqrt_pos.mpr (zero_lt_one.trans_le (hR₀.trans hR'))
  apply (div_le_div_iff₀ hs₀ (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ a/8*6)
  nlinarith only [h]

end KAM.III.History.LoudPhase
