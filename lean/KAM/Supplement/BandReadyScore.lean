import KAM.Supplement.BandPhysicalR
import KAM.Supplement.BandScore

/-! The fixed-bandwidth sampled upper bound on the original rotation
after allowing a finite initial prefix and a bounded delay factor. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III Filter
open Wiener (X proj)

theorem sample_band_upperR {ω C : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw)
    (reg : Shell.Regime ω 2 sp.γ C r) (d : ℕ) :
    ∃ Cmargin : ℝ, 0<Cmargin ∧ ∀ ε>0, ∀ᶠ j in atTop, ∀ m : ℕ,
      (m:ℝ)≤((d:ℝ)+1)*sp.P j-Cmargin*rad (sp.P j)*sp.P j →
      ∀ (G : X) (L : ℕ), (sp.Q j:ℝ)/2≤L → (L:ℝ)≤2*(sp.Q j:ℝ) →
        ‖G‖≤rad (sp.P j) → band m G → proj (cut (sp.P j)) G=G →
        sampleScore (sp.P j) (sp.Q j) L (axis ω r 0 G)≤Zd d+ε := by
  have hPos : ∀ j, 0<sp.P j := fun _ => ReadyPairs.den_pos hw _
  have hQPos : ∀ j, 0<sp.Q j := fun _ => ReadyPairs.den_pos hw _
  have hLow := band_low_jetR sp reg
  obtain ⟨C₀,K,hC₀,hK,hMain⟩ := band_physicalR sp reg d
  apply sample_band_upper_of hw reg sp.P sp.Q sp.p_top hPos hQPos (fun j => (sp.Q_bounds j).2) d
    ?_ (band_background_jets_of hw reg sp.P sp.p_top hPos hLow)
  refine ⟨C₀,K,hC₀,hK,?_⟩
  filter_upwards [hMain] with j hj
  intro m hm G L hL hLQ hG hBand
  obtain ⟨b,_,_,p,hp,he,hpRows,hErr⟩ := hj m hm G L hL hLQ hG hBand
  dsimp only at he hErr ⊢
  rw [← he] at hErr
  exact ⟨p,hp,hpRows,hErr⟩

end KAM.Supplement
