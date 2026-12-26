import KAM.I.ShellPhysical
import KAM.I.ShellRadius
import KAM.I.JacobiWaveReal

/-! Transfer from actual analytic disks to the Taylor error. Degree n+1
corresponds to the arithmetic profile q^n K(q). -/
noncomputable section
namespace KAM.I.Shell
open Fit Grid Envelope Filter Topology Asymptotics
open Jet (Forms Extends)
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {n : ℕ} {A : Forms}

theorem regime_of_H (hw : Irrational ω) (hs : 0 ≤ s)
    (hb : BddAbove (Set.range (H n (Strip.K ω (r-s)))))
    (hex : n = 0 → ∃ α g, 0 < g ∧ Strip.dioph ω α g ∧ 2*α+1 ≤ r) :
    ∃ τ γ C, Regime ω τ γ C r := by
  by_cases hn : n = 0
  · obtain ⟨α,g,hg,hd,hr⟩ := hex hn
    exact ⟨α,g,available hd hg hr⟩
  let a := (r-s-n)/2
  have hk : BddAbove (Set.range (Strip.K ω (2*a))) := by
    simpa only [show 2*a = r-s-n by unfold a;ring,Strip.H_eq_K] using hb
  have h₁ : (1:ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
  refine ⟨a,Strip.gamma ω a,available (Strip.dioph_gamma ω a) (Strip.gamma_pos_of_bdd hw hk) ?_⟩
  unfold a
  linarith

def remainder (ω r s : ℝ) (n : ℕ) (A : Forms) : ℝ → ℝ :=
  ballError (actual ω r s) (taylor (n+1) A)

theorem Regime.radius_transfer (h : Regime ω τ γ C r)
    (hw : Irrational ω) (hs : 0 ≤ s)
    (hb : BddAbove (Set.range (H n (Strip.K ω (r-s)))))
    (hz : ∀ x, diag A x 0 = 0)
    (he : ∀ j, 1 ≤ j → j ≤ n+1 → Extends ω r s j (fun x => diag A x j))
    (ht : ∃ u v b B : ℝ, ∃ a : X, Tests (n+1) ω (r-s) u v b B 1 (actual ω r s) a)
    (hd : ∃ l : ℝ, 0 < l ∧ ∀ N q : ℕ, N < q → ∃ f, ‖f‖ ≤ 1 ∧
      l * H n (Strip.K ω (r-s)) q ≤
        ‖diag A f (n+1) - diag A (proj N f) (n+1)‖) :
    remainder ω r s n A =Θ[𝓝[>] 0] scale n (Strip.K ω (r-s)) := by
  have hp := h.packet_available hw hs ((Strip.K_weight _ _).bdd hb)
  obtain ⟨u,v,b,B,a,hT⟩ := ht
  obtain ⟨L,hL,hu⟩ := h.coefficient_upper hw hs hb
  obtain ⟨l,hl,hlo⟩ := hd
  exact h.actual_radius_from_tests hw hs hb hp hT hz he hL hl
    (fun N f hf j hj => hu A j hj (he (j+1) (Nat.succ_pos j) (Nat.succ_le_succ hj))
      (Fit.size N) f hf)
    (fun N => hlo (Fit.size N))
end KAM.I.Shell
