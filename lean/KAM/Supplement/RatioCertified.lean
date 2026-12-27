import KAM.Supplement.JumpMain
import KAM.III.ProfileCertificateActual

/-! The strict numerical bounds follow from the trilogy's original certificate. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.II KAM.III KAM.III.Profile Filter
open scoped Topology

theorem physical_ratio_certified {ω : ℝ} {hw : Irrational ω} (h : WidePairs hw)
    (hd : ∀ᶠ j in atTop, h.delayRatio j ≤ 1) :
    Tendsto (fun j => actualJ ω r 0 (cut (h.P j)) (fun _ => True) (rad (h.P j)) /
      (rad (h.P j)*rho ω r (cut (h.P j)))) atTop (𝓝 (Profile.K/W)) ∧
    (1.0562731440295:ℝ) < Profile.K/W ∧ Profile.K/W < 1.0563687475419 :=
  ⟨(theorem_full_equivalents h hd).2.2, Profile.Certificate.cluster_constant_interval.2.2⟩

end KAM.Supplement
