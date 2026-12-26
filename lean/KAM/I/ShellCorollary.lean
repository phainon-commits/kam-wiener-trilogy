import KAM.I.ShellTransfer
import KAM.I.GridTests

/-! Paper I. The order of the Taylor polynomial is n+1. -/
noncomputable section
namespace KAM.I.Shell
open Fit Grid Envelope Filter Topology Asymptotics
open Jet (Forms Extends)
open Wiener (X proj)

structure Response (ω r s : ℝ) (n : ℕ) (A : Forms) : Prop where
  branch : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ x : X, ‖x‖ ≤ t₀ →
    let u := Jet.unpack s (actual ω r s x)
    Newton.Solution ω 0 (Jet.unpack r x) u ∧ Strip.RealSeq u ∧
      StrictMono (realLift u) ∧ Continuous (deriv (realLift u)) ∧
      (∀ t, 15/16 ≤ deriv (realLift u) t) ∧
      LiftSolution ω (realForce (Jet.unpack r x)) (realLift u) ∧
      ∀ H, LiftSolution ω (realForce (Jet.unpack r x)) H → H = realLift u
  estimate : remainder ω r s n A =Θ[𝓝[>] 0] scale n (Strip.K ω (r-s))
  compact : ∀ S : Set X, IsCompact S → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t, 0 < t → t ≤ δ → ∀ x ∈ S,
      ‖actual ω r s (t • x) - taylor (n+1) A (t • x)‖ ≤ ε*t^(n+1)
  fraction : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
    (remainder ω r s n A =O[𝓝[>] 0] power n δ ↔
      BddAbove (Set.range (Z n (Strip.K ω (r-s)) δ)))
  vanishing : ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
    (remainder ω r s n A =o[𝓝[>] 0] power n δ ↔
      Tendsto (Z n (Strip.K ω (r-s)) δ) atTop (𝓝 0))
  peano : remainder ω r s n A =o[𝓝[>] 0] (fun t : ℝ => t^(n+1)) ↔
    Tendsto (H n (Strip.K ω (r-s))) atTop (𝓝 0)
  next : remainder ω r s n A =O[𝓝[>] 0] (fun t : ℝ => t^(n+2)) ↔
    BddAbove (Set.range (H (n+1) (Strip.K ω (r-s))))
  strict : ¬ remainder ω r s n A =o[𝓝[>] 0] (fun t : ℝ => t^(n+2))

variable {ω r s : ℝ} {n : ℕ} {A : Forms}

theorem response_of_lower (hw : Irrational ω) (hs : 0 ≤ s)
    (hb : BddAbove (Set.range (H n (Strip.K ω (r-s)))))
    (hex : n = 0 → ∃ α g, 0 < g ∧ Strip.dioph ω α g ∧ 2*α+1 ≤ r)
    (hz : ∀ x, diag A x 0 = 0)
    (he : ∀ j, 1 ≤ j → j ≤ n+1 → Extends ω r s j (fun x => diag A x j))
    (hd : ∃ l : ℝ, 0 < l ∧ ∀ N q : ℕ, N < q → ∃ f, ‖f‖ ≤ 1 ∧
      l * H n (Strip.K ω (r-s)) q ≤
        ‖diag A f (n+1) - diag A (proj N f) (n+1)‖) :
    Response ω r s n A := by
  obtain ⟨τ,γ,C,h⟩ := regime_of_H hw hs hb hex
  have w := Strip.K_weight ω (r-s)
  have hk := w.bdd hb
  have htest := h.tests hw hs hk (h.packet_available hw hs hk) (n+1) (Nat.succ_pos n)
  have hr := h.radius_transfer hw hs hb hz he htest hd
  have h₁ : power n 1 = (fun t : ℝ => t^(n+2)) := by
    funext t
    rw [power,← Nat.cast_succ,Real.rpow_natCast]
  refine ⟨⟨_,small_pos τ h.positive r,fun _ => h.closed_ball hw hs hk⟩,hr,
    fun _ => h.actual_compact hw hs hb hz he,
    fun _ => w.response_bigO hb hr,fun _ => w.response_littleO hb hr,?_,?_,?_⟩
  · have hp₀ : power n 0 = fun t : ℝ => t^(n+1) := by funext t; rw [power, add_zero, Real.rpow_natCast]
    have hz₀ : Z n (Strip.K ω (r-s)) 0 = H n (Strip.K ω (r-s)) := by funext q; simp [Z]
    rw [← hp₀,← hz₀]
    exact w.response_littleO hb hr le_rfl zero_lt_one
  · rw [← h₁]
    exact endpoint_bounded hb hr
  · rw [← h₁]
    exact endpoint_obstruction hw hb hr

end KAM.I.Shell
