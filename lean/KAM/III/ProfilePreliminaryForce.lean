import KAM.III.ProfilePreliminaryScale
import KAM.III.ProfilePreliminaryAxis

/-! The preliminary lift is realized by a small force with an observed truncation. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II Filter
open Wiener (X proj)

theorem preliminary_force_eventually {B : ℝ} (hB : 0 ≤ B) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ P : ℝ in atTop,
      ∀ {rot : ℝ} {D : ℕ} (p : ℤ) (a : ℝ), P^(0.281:ℝ)/4 ≤ (D:ℝ) →
        (D:ℝ) ≤ P^(0.281:ℝ) → |a| ≤ B*P^(-1.0009:ℝ) →
        |(D:ℝ)*rot-(p:ℝ)| ≤ (D:ℝ)⁻¹ →
      let ε := P^(-0.00002:ℝ)
      let M := ⌊P^(0.8:ℝ)⌋₊
      ∃ F : X, ‖F‖ ≤ E*P^(-0.1548:ℝ) ∧ ‖F-proj M F‖ ≤ E*P^(-8:ℝ) ∧
        ∀ x : ℝ,
          preliminaryLift a ε D (x+rot)+preliminaryLift a ε D (x-rot)-
              2*preliminaryLift a ε D x =
            Shell.realForce (Jet.unpack r F) (preliminaryLift a ε D x) := by
  obtain ⟨A,C,hA,hC,hForce⟩ := preliminary_force_data
  obtain ⟨E,hE,hScale⟩ := preliminary_scale hA hB hC
  refine ⟨E,hE,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hScale] with P hP h
  intro rot D p a hD hD' ha hd
  let ε := P^(-0.00002:ℝ)
  let M := ⌊P^(0.8:ℝ)⌋₊
  let d := (D:ℝ)*rot-(p:ℝ)
  have hp := zero_lt_one.trans_le hP
  have hD₀ : 0 < D := Nat.cast_pos.mp ((by positivity : 0<P^(0.281:ℝ)/4).trans_le hD)
  obtain ⟨hε,hε',hM,hA,h₈,h₂₄⟩ := h D a d hD hD' ha hd
  obtain ⟨F,hF,hPeriodic,hMean,hJet,hEq⟩ := hForce (a:=a) (rot:=rot) hε hε' hD₀ p hA
  let V₈ := C*|a| *ε⁻¹^10*d^2
  let V₂₄ := C*|a| *ε⁻¹^26*d^2
  have hF₈ : ∀ y, |iteratedDeriv 8 F y| ≤ V₈ := hJet 8 (by decide)
  have hF₂₄ : ∀ y, |iteratedDeriv 24 F y| ≤ V₂₄ := hJet 24 (by decide)
  obtain ⟨F₀,hF₀,hMass,hTail⟩ := build_weighted_smooth_real_force hF hPeriodic hMean hD₀
    (show 0≤V₈ by unfold V₈; positivity) (show 0≤V₂₄ by unfold V₂₄; positivity) hF₈ hF₂₄
  refine ⟨F₀,hMass.trans h₈,(hTail M hM).trans h₂₄,?_⟩
  intro x
  rw [hF₀,hEq]

end KAM.III.Profile
