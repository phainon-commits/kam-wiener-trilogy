import KAM.Supplement.BandTailForce
import KAM.Supplement.BandLateSource

/-! Strip energy of the exact source entering the first inverse. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)

theorem band_source_energy {ω ρ : ℝ} {f u : Strip.Seq} (hu : Solution ω ρ f u)
    (hreal : RealSeq u) (hρ : 0 < ρ) {S : ℕ} (hS : 0 < S) (hρS : 2*ρ ≤ 1/(S:ℝ))
    {R : X} (hR : proj S R = R) :
    let X := conv (Newton.slope u) (compose (Jet.unpack r R) u)
    Mem ρ X ∧ Energy ρ X (2*size (2/(S:ℝ)) (Jet.unpack r R)) := by
  let F := Jet.unpack r R
  let U := compose F u
  let A := Newton.slope u
  let X := conv A U
  have hs := source_sup hu hreal hρ hρS (Nat.cast_pos.mpr hS) (force_of_proj r hR)
  have hA := mem_slope hu.deriv
  have hAb := slope_size hu.deriv hu.small
  have hX : Mem ρ X := (hA.product hs.1 hρ.le).1
  have hB (z : ℂ) (hz : |z.im| < ρ) : ‖eval X z‖ ≤ 2*size (2/(S:ℝ)) F := by
    change ‖eval (conv A U) z‖ ≤ 2*size (2/(S:ℝ)) F
    rw [hA.eval_conv hs.1 hz.le,norm_mul]
    exact mul_le_mul ((hA.eval_bound hz.le).trans hAb) (hs.2 z hz) (norm_nonneg _) (by norm_num)
  exact ⟨hX,energy_open hρ (fun _ _ hw => (hX.restrict hw.le).1) hB⟩

end KAM.Supplement
