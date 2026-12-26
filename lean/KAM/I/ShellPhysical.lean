import KAM.I.ShellBeyond
import KAM.I.WaveFamily

/-! All upper tails with a single choice of smallness and constants. -/
noncomputable section
namespace KAM.I.Shell
open Fit Grid Envelope
open Jet (Forms Extends)
open Wiener (proj X)

variable {ω τ γ C r s : ℝ} {n : ℕ}

theorem Regime.packet_available (h : Regime ω τ γ C r)
    (hw : Irrational ω) (hs : 0 ≤ s)
    (hk : BddAbove (Set.range (Strip.K ω (r-s)))) : packet ω τ C r s :=
  Strip.wave_family hw hk (by norm_num) (K_pos τ h.positive r) (Real.exp_pos _) hs

theorem Regime.coefficient_upper (h : Regime ω τ γ C r)
    (hw : Irrational ω) (hs : 0 ≤ s)
    (hb : BddAbove (Set.range (H n (Strip.K ω (r-s))))) :
    ∃ L : ℝ, 0 < L ∧ ∀ (A : Forms) (j : ℕ), j ≤ n →
      Extends ω r s (j+1) (fun x => diag A x (j+1)) →
      ∀ (N : ℕ) (f : X), ‖f‖ ≤ 1 →
      ‖diag A f (j+1) - diag A (proj N f) (j+1)‖ ≤
        L * beyond j (Strip.K ω (r-s)) N := by
  have hk := (Strip.K_weight ω (r-s)).bdd hb
  have hp := h.packet_available hw hs hk
  obtain ⟨B,hB,hd⟩ := h.disk_phi hw hs (by linarith [Strip.K_exponent hw hk]) hk hp
  obtain ⟨c,hc,hc',hR⟩ := pick_radii τ r h.positive
  refine ⟨2*(c⁻¹)^n*B,by positivity,?_⟩
  exact fun _ _ hj he => (hd (hR c hc le_rfl)).row_upper hw hs hc hc' hb hB hj he

end KAM.I.Shell
