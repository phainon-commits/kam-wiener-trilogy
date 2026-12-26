import KAM.I.ShellReal
import KAM.I.LiftUnique
import KAM.I.Diophantine

/-! Existence and uniqueness on the full real ball and convergence of the
same dyadic approximants for every admissible weight. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton Filter Topology

variable {ω τ γ C r p : ℝ} {f v : Strip.Seq} {z : ℂ}

theorem available (hd : dioph ω τ γ) (hg : 0 < γ) (hr : 2*τ+1 ≤ r) :
    ∃ C, Regime ω τ γ C r := by
  have ht : 0 ≤ τ := zero_le_one.trans (hd.exponent hg)
  obtain ⟨B,hB,h⟩ := standard_bounds ht
  exact ⟨B/γ,ht,hg,hd,div_pos hB hg,h hg hd,hr⟩

theorem same_limit {U : ℕ → Strip.Seq} {q : ℝ} {w : Strip.Seq}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (h : Converges p U v) (g : Converges q U w) : v = w :=
  funext fun i => tendsto_nhds_unique (h.coeff hp i) (g.coeff hq i)

theorem Regime.upgrade (h : Regime ω τ γ C r) (d : Data r f) (hz : RealParameter τ C r z)
    (hw : Irrational ω) (hv : Converges (r-2*τ) (branch ω τ C r f z) v)
    (hp : 0 ≤ p) (hr : p ≤ r)
    (hk : BddAbove (Set.range (Strip.K ω (r-p)))) :
    Converges p (branch ω τ C r f z) v := by
  obtain ⟨V,hV⟩ := hk
  have hv' : 0 < V := (Strip.K_pos hw (r-p) (q := 1) zero_lt_one).trans_le (hV (Set.mem_range_self _))
  have hm : TwoMajorant ω (r-p) 0 V 1 := by
    intro k hpos
    have hk := hV (Set.mem_range_self k)
    rw [Strip.K_ratio] at hk
    have hh : 0 < (k:ℝ) := by exact_mod_cast hpos
    refine ((div_le_iff₀ (Real.rpow_pos_of_pos hh _)).mp hk).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hv'.le
  obtain ⟨w,ht⟩ := h.optimal d hz hp hr hw hv' hm
  rwa [same_limit (by linarith [h.smooth]) hp hv ht]

/-- The radius is uniform in the real unit ball. A competitor need only be
a continuous normalized degree-one lift satisfying the same equation. -/
theorem real_branch (hw : Irrational ω) (hd : dioph ω τ γ) (hg : 0 < γ)
    (hr : 2*τ+1 ≤ r) :
    ∃ C, Regime ω τ γ C r ∧ 0 < small τ C r ∧
      ∀ f, Data r f → ∀ x : ℝ, |x| ≤ small τ C r →
      ∃ v, Solution ω 0 ((x:ℂ) • f) v ∧ RealSeq v ∧
        StrictMono (realLift v) ∧ Continuous (deriv (realLift v)) ∧
        LiftSolution ω (realForce ((x:ℂ) • f)) (realLift v) ∧
        (∀ H, LiftSolution ω (realForce ((x:ℂ) • f)) H → H = realLift v) ∧
        Converges (r-2*τ) (branch ω τ C r f x) v ∧
        ∀ p, 0 ≤ p → p ≤ r → BddAbove (Set.range (Strip.K ω (r-p))) →
          Converges p (branch ω τ C r f x) v := by
  obtain ⟨C,h⟩ := available hd hg hr
  refine ⟨C,h,small_pos τ h.positive r,?_⟩
  intro f d x hx
  have hz : RealParameter τ C r (x:ℂ) := ⟨rfl,by simpa using hx⟩
  obtain ⟨v,hv⟩ := h.endpoint d hz
  obtain ⟨hs,hreal⟩ := h.equation d hz (by linarith : 0 ≤ r-2*τ) hv
  obtain ⟨hm,hc⟩ := axis_increasing hs
  have ha := axis_solution hs hreal
  exact ⟨v,hs,hreal,hm,hc,ha,fun _ => LiftSolution.unique hw ha hm,hv,
    fun _ => h.upgrade d hz hw hv⟩

end KAM.I.Shell
