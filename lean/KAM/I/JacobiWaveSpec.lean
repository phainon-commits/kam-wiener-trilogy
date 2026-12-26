import KAM.I.JetMixed
import KAM.I.FitShell
import KAM.I.JetWiener

/-! Interface from the actual solution to disk coefficient estimates. -/
namespace KAM.I.Fit
open Wiener (X L1)
open Filter Topology

structure DiskData (ω r s c t : ℝ) (B H : X → ℕ → ℝ) (F : X → X) : Prop where
  zero : F 0 = 0
  limit : ∀ x, ‖x‖ ≤ 1 →
    Tendsto (fun n => F (t • pref (n+1) x)) atTop (𝓝 (F (t • x)))
  high : ∀ x, ‖x‖ ≤ 1 → ∀ i, c < t*size i →
    ‖F (t • pref (i+1) x) - F (t • pref i x)‖ ≤ t * H x i
  disk : ∀ x, ‖x‖ ≤ 1 → ∀ i,
    let R := 2*c / (size i : ℝ)
    ∃ U V : ℂ → L1,
      Jet.SolutionDisk ω s ((R:ℂ) • Jet.unpack r (pref (i+1) x)) U ∧
      Jet.SolutionDisk ω s ((R:ℂ) • Jet.unpack r (pref i x)) V ∧
      (∀ z : ℝ, 0 < z → z ≤ 1/2 → U z = (F ((R*z) • pref (i+1) x)).val) ∧
      (∀ z : ℝ, 0 < z → z ≤ 1/2 → V z = (F ((R*z) • pref i x)).val) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖U z - V z‖ ≤ R * B x i

end KAM.I.Fit
