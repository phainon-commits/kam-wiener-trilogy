import KAM.III.PairLoudStationaryLower
import KAM.III.PairLoudQuadraticNormal

noncomputable section
namespace KAM.III.History.LoudPhase
open Finset

theorem stationary_rows_band {A B U L P η : ℝ} (hA : 0 ≤ A) (hAB : A < B) (hB : B ≤ 1)
    (hU : 0 < U) (hL : 0 < L) (hP : 0 < P) (hη : 0 < η)
    (hη' : Real.exp η ≤ 11/10) (hlarge : 2 ≤ (L/P)*η*(B-A)) :
    ∃ S : Finset ℤ, (L/P)*η*(B-A)/2 ≤ (S.card:ℝ) ∧
      ∀ l ∈ S, let y₀ := stationaryPoint L η P l
      y₀ ∈ Set.Icc A B ∧ L*Real.exp (η*y₀)=(l:ℝ)*P ∧ |(l:ℝ)*P-L| ≤ L/10 := by
  obtain ⟨S,hS,h⟩ := stationary_rows hA hAB hU hL hP hη hlarge
  refine ⟨S,hS,fun l hl => ?_⟩
  obtain ⟨ha,hb,he⟩ := h l hl
  let y₀ := stationaryPoint L η P l
  change L/U*Real.exp (η*y₀)-(l:ℝ)*P/U=0 at he
  have hEq : L*Real.exp (η*y₀)=(l:ℝ)*P := by
    field_simp at he
    linarith only [he]
  have hlo : 1 ≤ Real.exp (η*y₀) := by
    rw [← Real.exp_zero]
    exact Real.exp_monotone (mul_nonneg hη.le (hA.trans ha))
  have hhi : Real.exp (η*y₀) ≤ 11/10 :=
    (Real.exp_monotone (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb.trans hB) hη.le)).trans hη'
  refine ⟨⟨ha,hb⟩,hEq,?_⟩
  rw [← hEq,show L*Real.exp (η*y₀)-L=L*(Real.exp (η*y₀)-1) by ring,
    abs_mul,abs_of_pos hL,abs_of_nonneg (sub_nonneg.mpr hlo)]
  exact (mul_le_mul_of_nonneg_left (show Real.exp (η*y₀)-1≤1/10 by linarith only [hhi])
    hL.le).trans_eq (by ring)

theorem mass_from_curvature_rows {A B U L P η c : ℝ}
    (hA : 0 ≤ A) (hAB : A < B) (hB : B ≤ 1) (hU : 0 < U) (hL : 0 < L)
    (hP : 0 < P) (hη : 0 < η) (hη' : Real.exp η ≤ 11/10)
    (hlarge : 2 ≤ (L/P)*η*(B-A)) (hc : 0 ≤ c)
    (f : Fin 4 → ℤ → ℂ)
    (hmass : ∀ l : ℤ, let y₀ := stationaryPoint L η P l
      y₀ ∈ Set.Icc A B → L*Real.exp (η*y₀)=(l:ℝ)*P →
       c/Real.sqrt (L*η/U) ≤ ‖f 0 l-f 1 l-f 2 l+f 3 l‖) :
    ∃ S : Finset ℤ, ∃ i : Fin 4, (∀ l ∈ S, |(l:ℝ)*P-L| ≤ L/10) ∧
      c*(B-A)/8*(Real.sqrt (L*η*U)/P) ≤ ∑ l ∈ S, ‖f i l‖ := by
  obtain ⟨S,hS,hr⟩ := stationary_rows_band hA hAB hB hU hL hP hη hη' hlarge
  have hR : 0 < L*η/U := by positivity
  obtain ⟨i,hi⟩ := stationary_choose_lift S f hR hc (fun l hl => hmass l (hr l hl).1 (hr l hl).2.1)
  refine ⟨S,i,fun l hl => (hr l hl).2.2,?_⟩
  have hs : 0 < Real.sqrt (L*η/U) := Real.sqrt_pos.mpr hR
  have hS' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hS hc)
    (show 0 ≤ 4*Real.sqrt (L*η/U) by positivity)
  refine (le_of_eq ?_).trans (hS'.trans hi)
  have he : Real.sqrt (L*η*U) = Real.sqrt (L*η/U)*U := by
    rw [show L*η*U=L*η/U*U^2 by field_simp,Real.sqrt_mul hR.le,Real.sqrt_sq hU.le]
  rw [he]
  field_simp [hs.ne']
  have H := Real.sq_sqrt hR.le
  have H' : U*Real.sqrt (L*η/U)^2=L*η := by rw [H]; field_simp
  nlinarith only [congrArg (fun x : ℝ => 8*c*(B-A)*x) H']

end KAM.III.History.LoudPhase
