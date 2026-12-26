import KAM.I.ShellHol

/-! An exact input is fixed by every recorded Newton operation. This also
identifies the zero final-shell multiplier for complex parameters. -/
noncomputable section
namespace KAM.I.Newton
open Strip Filter Topology

theorem Solution.source_vanish {ρ ω : ℝ} {F u : Strip.Seq} (h : Solution ω ρ F u)
    (hr : 0 ≤ ρ) (hf : Force F) : source ω F u = 0 := by
  apply (mem_source hr h.mem h.deriv hf ω).eval_ext (mem_zero 0) hr le_rfl
  intro x
  have hx : |(x:ℂ).im| ≤ ρ := by simpa using hr
  rw [eval_source h.mem h.deriv hf ω hx,h.exact_eq _ hx]
  simp [eval]

theorem Trace.fixed {ω r s : ℝ} {F u v : Strip.Seq}
    (h : Trace ω r s F u v) (hr : 0 ≤ r) (hs : 0 < s) (hu : Mem 0 u)
    (hn : u 0 = 0) (he : source ω F u = 0) : v = u := by
  obtain ⟨w,⟨b,_,_,_,_,hw⟩,_,_,_,_,y,hy,_,hfix,rfl⟩ := h
  have hw₀ : w = 0 := by
    rw [hw,correctionWave,he]
    simp [solveMinus,solvePlus,adjusted,show conv b 0 = 0 by funext i; simp [conv]]
  have hy₀ : y = 0 := by
    rw [hw₀] at hfix
    have hp : 0 ≤ r+s+s := by linarith
    apply (hy.restrict hp).1.eval_ext (mem_zero 0) le_rfl le_rfl
    intro x
    rw [← hfix, eval_compose hy (mem_zero _) (by simpa using hp)]
    simp [eval]
  rw [candidate,hy₀,zero_add,compose_zero le_rfl hu,recenter,hn]
  funext i
  simp [shift,spike]

end KAM.I.Newton

namespace KAM.I.Shell
open Strip Newton Filter Topology

theorem Regime.last_zero {ω τ γ C r : ℝ} {f : Strip.Seq} {z : ℂ} {n : ℕ}
    (h : Regime ω τ γ C r) (d : Data r f) (hz : Allowed τ C r n z) :
    Shell.last ω τ C r n f z 0 = branch ω τ C r f z n := by
  have hs := (h.last d hz (θ := 0) (by simp)).2.produced
  rw [loadBand,mul_zero,zero_smul,add_zero] at hs
  obtain ⟨U,h₀,_,ha,ht⟩ := hs
  have hp := (h.at_level d hz).1
  have hρ := (radius_pos (half_pos (level_pos n))).le
  have he := hp.solution.source_vanish hρ hp.force
  have hu := (hp.solution.mem.restrict hρ).1
  have hh (i : ℕ) : U i = branch ω τ C r f z n := by
    induction i with
    | zero => exact h₀
    | succ i ih =>
      have hj := (ha i).trace_step
      rw [ih] at hj
      have hδ := delta_pos (level_pos n)
      exact hj.fixed ((radius_pos (level_pos n)).le.trans (width_lower hδ _).le)
        (loss_pos hδ i) hu hp.solution.normalized he
  funext k
  exact tendsto_nhds_unique (ht k) (tendsto_const_nhds.congr fun i => congrFun (hh i).symm k)

end KAM.I.Shell
