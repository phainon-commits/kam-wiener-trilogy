import KAM.Supplement.JumpFull
import KAM.Supplement.JumpCases
import KAM.Supplement.RatioLimits
import KAM.Supplement.JumpVariation

/-! The three principal results for paired jumps. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

variable {hw : Irrational ω} (h : WidePairs hw)

/-- The linear and the two nonlinear formulas have the same varying delay term. -/
theorem theorem_full :
    Tendsto (fun j => 4*Real.pi^2*rho ω r (cut (h.P j))/(h.Q j:ℝ)^(2-r) -
      max W (h.delayRatio j)) atTop (𝓝 0) ∧
    asymptoticRisk ω h.P h.Q (fun _ _ => True) (fun j => max Profile.K (h.delayRatio j)) :=
  ⟨h.delayed_linear_comparison,(wide_inputs h).unrestricted⟩

/-- Both physical equivalents and the limiting gain under the original delay. -/
theorem theorem_full_equivalents (hd : ∀ᶠ j in atTop, h.delayRatio j ≤ 1) :
    Tendsto (fun j => actualJ ω r 0 (cut (h.P j)) (fun _ => True) (rad (h.P j)) /
        ((Profile.K/(4*Real.pi^2))*(h.P j:ℝ)^(-12953/2500:ℝ))) atTop (𝓝 1) ∧
    Tendsto (fun j => actualB ω r 0 (cut (h.P j)) (fun _ => True) (rad (h.P j)) /
        ((Profile.K/(4*Real.pi^2))*(h.P j:ℝ)^(-12953/2500:ℝ))) atTop (𝓝 1) ∧
    Tendsto (fun j => actualJ ω r 0 (cut (h.P j)) (fun _ => True) (rad (h.P j)) /
        (rad (h.P j)*rho ω r (cut (h.P j)))) atTop (𝓝 (Profile.K/W)) := by
  have hr := (wide_inputs h).unrestricted_limit (h.ceiling_of_original hd)
  obtain ⟨hJ,hB⟩ := physical_power_equivalences_of_risk h hr
  exact ⟨hJ,hB,physical_ratio_of_delay_at_most_one h hr hd⟩

/-- One positive observation frequency, with and without the nonzero multiples of P. -/
theorem theorem_bands_single :
    asymptoticRisk ω h.P h.Q (fun _ => Sparse 1) (fun j => max (Zd 1) (h.delayRatio j)) ∧
    asymptoticRisk ω h.P h.Q (fun j G => Sparse 1 G ∧ early (h.P j) (cut (h.P j)) G)
      (fun j => max W (h.delayRatio j)) :=
  (wide_inputs h).both_single

/-- The upper margin is uniform over all bandwidth sequences, including degree zero. -/
theorem theorem_bands (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ → ℕ, inBand h.P m d C →
      asymptoticRisk ω h.P h.Q (fun j => band (m j))
        (fun j => max (Zd d) (h.delayRatio j)) ∧
      asymptoticRisk ω h.P h.Q (fun j => early (h.P j) (m j))
        (fun j => max (Zd d) (h.delayRatio j)) :=
  (wide_inputs h).both_bands d

/-- The two sparsity classes have identical main terms. -/
theorem theorem_few (s : ℕ) :
    asymptoticRisk ω h.P h.Q (fun _ => Sparse s)
      (fun j => max (Zsharp s) (h.delayRatio j)) ∧
    asymptoticRisk ω h.P h.Q (fun j => few (h.P j) s)
      (fun j => max (Zsharp s) (h.delayRatio j)) ∧
    (∃ (b : ℤ) (p : Phase), sparse s p ∧ B b p = Zsharp s) ∧
    Zsharp 0 = W ∧ Zsharp 1 = Zd 1 ∧ StrictMono Zsharp ∧
    Tendsto Zsharp atTop (𝓝 Profile.K) := by
  obtain ⟨h₁,h₂⟩ := (wide_inputs h).both_sparse s
  exact ⟨h₁,h₂,Zsharp_attained s,Zsharp_zero,Zsharp_one_eq_Zd_one,Zsharp_strictMono,
    Zsharp_tendsto_K⟩

end KAM.Supplement
