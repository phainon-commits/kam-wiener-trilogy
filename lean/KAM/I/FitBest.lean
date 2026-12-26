import KAM.I.ShellPhysical
import KAM.I.GridTests

/-! Whole-ball approximation for the actual solution, including the dyadic witness. -/
namespace KAM.I.Shell
open Wiener (X)
open Fit Grid Envelope
variable {ω τ γ C r s : ℝ}

theorem Regime.actual_best (h : Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hk : BddAbove (Set.range (Strip.K ω (r-s))))
    (m : ℕ) (hm : 0 < m) :
    ∃ ε R S : ℝ, 0 < ε ∧ 0 < R ∧ 0 < S ∧ ∀ t, 0 < t → t ≤ R →
      ε*(t*M m (Strip.K ω (r-s)) t) ≤ bestError m (actual ω r s) t ∧
      bestError m (actual ω r s) t ≤ S*(t*M m (Strip.K ω (r-s)) t) := by
  have hp := h.packet_available hw hs hk
  obtain ⟨c,B,P,hc,hc',hB,_,hP⟩ := h.actual_fit hw hs hk hp m
  obtain ⟨u,v,b,L,a,d⟩ := h.tests hw hs hk hp m hm
  have hd : Tests m ω (r-s) u v b L c (actual ω r s) a :=
    ⟨d.unit,d.positive,d.ray,fun t ht ht' => d.mixed t ht (ht'.trans hc')⟩
  exact best_assembly hw hk hc hc' hB hc hP hd

theorem Regime.actual_witness (h : Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hk : BddAbove (Set.range (Strip.K ω (r-s)))) (m : ℕ) :
    ∃ c S : ℝ, ∃ P : ℕ → X → X, 0 < c ∧ 0 < S ∧ Section m ω r s P ∧
      ∀ t, 0 < t → t ≤ c → ∃ N, t * size N ≤ c ∧ c < t * size (N+1) ∧
        DegreeLE m (P (N+1)) ∧ ∀ x, ‖x‖ ≤ t →
          ‖actual ω r s x - P (N+1) x‖ ≤ S*(t*M m (Strip.K ω (r-s)) t) := by
  obtain ⟨c,B,P,hc,hc',hB,hsec,hP⟩ := h.actual_fit hw hs hk (h.packet_available hw hs hk) m
  exact ⟨c,2*B/c^m,P,hc,by positivity,hsec,fun t ht ht' =>
    fit_ball hk ht ht' hc' hB.le (hP t ht ht')⟩

end KAM.I.Shell
