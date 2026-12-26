import KAM.I.ShellTail
import KAM.I.ShellFractional

/-! The full ball and its Taylor polynomial in one Wiener chart. -/
noncomputable section
namespace KAM.I.Shell
open Fit Grid Envelope
open Wiener (X proj)
open Jet (Forms Extends)
open Filter Topology Asymptotics

variable {ω τ γ C r s l L : ℝ} {n : ℕ} {A : Forms}

theorem Regime.actual_radius_from_tests (h : Regime ω τ γ C r)
    (hw : Irrational ω) (hs : 0 ≤ s)
    (hb : BddAbove (Set.range (H n (Strip.K ω (r-s)))))
    (hwave : packet ω τ C r s)
    {u v b B : ℝ} {a : X}
    (ht : Tests (n+1) ω (r-s) u v b B 1 (actual ω r s) a)
    (hz : ∀ x, diag A x 0 = 0)
    (he : ∀ j, 1 ≤ j → j ≤ n+1 → Extends ω r s j (fun x => diag A x j))
    (hL : 0 < L) (hl : 0 < l)
    (hu : ∀ N, ∀ f, ‖f‖ ≤ 1 → ∀ j, j ≤ n →
      ‖diag A f (j+1) - diag A (proj (Fit.size N) f) (j+1)‖ ≤
        L * beyond j (Strip.K ω (r-s)) (Fit.size N))
    (hd : ∀ N q, Fit.size N < q → ∃ f, ‖f‖ ≤ 1 ∧
      l * H n (Strip.K ω (r-s)) q ≤
        ‖diag A f (n+1) - diag A (proj (Fit.size N) f) (n+1)‖) :
    ballError (actual ω r s) (taylor (n+1) A) =Θ[𝓝[>] 0] scale n (Strip.K ω (r-s)) := by
  have hk := Strip.K_weight ω (r-s)
  obtain ⟨c,D,P,hc,hc',hD,p,hdisk⟩ := h.actual_fit hw hs (hk.bdd hb) hwave (n+1)
  have ht' : Tests (n+1) ω (r-s) u v b B c (actual ω r s) a :=
    ⟨ht.unit,ht.positive,ht.ray,fun t hp h' => ht.mixed t hp (h'.trans hc')⟩
  have htail := p.tail_data hz he hu hd
  obtain ⟨ε,R,S,hε,hR,_,hest⟩ := radius_assembly hw hb hc hc' hD hc hl hL hdisk ht' htail
  refine theta_of_bounds hε hR ?_ hest
  exact fun t hp => mul_nonneg (by positivity) (hk.D_nonneg hb t)

end KAM.I.Shell
