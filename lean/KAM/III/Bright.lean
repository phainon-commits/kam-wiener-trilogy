import KAM.III.BrightPhysical
import KAM.III.BrightLow
import KAM.III.BrightTrace
import KAM.III.BrightDyadic

/-! Low-window estimates and the physical cell decomposition for all sufficiently late scales. -/
noncomputable section
namespace KAM.III.Bright
open Filter

theorem physical_layers_eventually : ∃ K : ℝ, 1 ≤ K ∧
    ∀ C : ℝ, ∀ᶠ P : ℝ in atTop,
      ∀ {u v : KAM.I.Strip.Seq} {w : ℝ} {U : ℕ},
      0 ≤ w → P^(0.5:ℝ)/2 ≤ (U:ℝ) →
      Flow.EndpointJets u v (U:ℝ) P C →
      (∀ x, |Flow.liftJet v 3 x| ≤ P^(0.996:ℝ)) →
      Nonempty (Layer P U (layerThreshold P w) (Flow.liftJet v 2)
        (weight (Flow.liftJet v 2) (layerThreshold P w))
        ((2*K/layerThreshold P w)*P^(0.996:ℝ)) (max 44 (29*K))) := by
  obtain ⟨K,hK,h⟩ := physical_layers
  refine ⟨K,hK,fun C => ?_⟩
  have h₁ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0000199)).eventually
    (eventually_ge_atTop (4*C))
  have h₂ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.08042)).eventually
    (eventually_ge_atTop (16:ℝ))
  have h₃ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00842)).eventually
    (eventually_ge_atTop (2*K))
  filter_upwards [eventually_ge_atTop (1:ℝ),h₁,h₂,h₃] with P hp h₁ h₂ h₃
  exact fun hw hU hjet hthird => h hp hw hU hjet hthird h₁ h₂ h₃

end KAM.III.Bright

