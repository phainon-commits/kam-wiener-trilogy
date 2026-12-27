import KAM.Supplement.JumpMain

/-! Frequency budgets at both endpoints and across a transition window. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

variable {hw : Irrational ω} (h : WidePairs hw)

/-- The two endpoints, all transition windows, both losses and both counting conventions. -/
theorem corollary_logclaim (hd : ∀ᶠ j in atTop, h.delayRatio j ≤ 1) :
    (∀ z : ℝ, W < z → z < Zd 1 →
      logarithmic ω h.P h.Q (fun j => h.P j-1) z) ∧
    (∀ z : ℝ, W < z → z < Profile.K →
      logarithmic ω h.P h.Q (fun j => cut (h.P j)) z) ∧
    (∀ (d : ℕ) (z : ℝ), 0 < d → Zd (d-1) < z → z < Zd d →
      logTransition ω h.P h.Q d z) ∧
    (∀ n : ℕ → ℕ, Tendsto (fun j => (n j:ℝ)/log (h.P j)) atTop atTop →
      ∀ b : CountRange,
        riskLimit ω h.P h.Q (fun j => counted b (h.P j) (h.P j-1) (n j)) (Zd 1) ∧
        riskLimit ω h.P h.Q (fun j => counted b (h.P j) (cut (h.P j)) (n j)) Profile.K) := by
  have u := wide_inputs h
  have ha := h.ceiling_of_original hd
  obtain ⟨h₁,h₂⟩ := u.both_logs ha
  exact ⟨h₁,h₂,fun _ _ => u.transitions ha,fun _ => u.superlog ha⟩

/-- Specialization to the denominator sequence of the trilogy. -/
theorem original_log_transition (s : SparsePairs hw) {d : ℕ} {z : ℝ}
    (hp : 0 < d) (hz : Zd (d-1) < z) (hz' : z < Zd d) :
    logTransition ω s.P s.Q d z :=
  (corollary_logclaim s.wide s.wide_delay).2.2.1 d z hp hz hz'

theorem original_growing_limits (s : SparsePairs hw) {n : ℕ → ℕ}
    (hn : Tendsto (fun j => (n j:ℝ)/log (s.P j)) atTop atTop) (b : CountRange) :
    riskLimit ω s.P s.Q (fun j => counted b (s.P j) (s.P j-1) (n j)) (Zd 1) ∧
    riskLimit ω s.P s.Q (fun j => counted b (s.P j) (cut (s.P j)) (n j)) Profile.K :=
  (corollary_logclaim s.wide s.wide_delay).2.2.2 n hn b

end KAM.Supplement
