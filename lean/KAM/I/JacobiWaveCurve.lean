import KAM.I.JacobiWaveDisk

/-! Identification of the finite-jet disks with the genuine prefixes. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton Filter Topology
open Wiener (X L1)

variable {ω τ γ C r s R : ℝ} {f : Strip.Seq} {x : X} {n : ℕ}

theorem Regime.curve_disk (h : Regime ω τ γ C r) (d : Data r f) (hs : 0 ≤ s)
    (hr : 0 < R) (hm : 2*R ≤ small τ C r / level n) :
    Jet.SolutionDisk ω s ((R:ℂ) • cut n f) (Shell.curve ω τ C r s R n f) := by
  let S := Metric.ball (0:ℂ) 2
  let U := fun z : ℂ => branch ω τ C r f (R*z) n
  have ha (z) (hz : z ∈ S) := allowed_disk hr hm (z := z) (by simpa using (Metric.mem_ball.mp hz).le)
  have hl := radius_pos (half_pos (level_pos n))
  have hb : Bound S (radius (level n/2)) (1/16) U := by
    intro z hz
    have ht := (h.at_level d (ha z hz)).1.solution
    exact ⟨ht.mem,(norm_by_derivative ht.deriv ht.normalized).trans ht.small⟩
  have hhol := h.curve d Metric.isOpen_ball
    ((differentiableOn_const (R:ℂ)).mul differentiableOn_id) ha
  have hd := Fit.chart_hol hs hl Metric.isOpen_ball hhol hb
  have hread (z : ℂ) (hz : z ∈ S) : Jet.read s (Shell.curve ω τ C r s R n f z) = U z :=
    chart_read (h.prefix_mem d hs (ha z hz)).1
  have hsub : Metric.closedBall (0:ℂ) 1 ⊆ S := Metric.closedBall_subset_ball (by norm_num)
  have hreal (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : (t:ℂ) ∈ S :=
    hsub (by simpa [Metric.mem_closedBall,abs_of_pos ht] using ht')
  constructor
  · exact hd.diffContOnCl_ball hsub
  · refine ⟨conversion s * (level n/2)^s * (1/16),?_⟩
    intro z hz
    have hh := h.prefix_mem d hs (ha z (hsub (by simpa [Metric.mem_closedBall] using hz)))
    exact (Fit.chart_norm s hh.1).trans_le hh.2
  · unfold Shell.curve
    rw [mul_zero,h.branch_zero d]
    simp [Fit.chart]
  · intro t ht ht'
    rw [hread t (hreal t ht ht')]
    exact (h.at_level d (ha t (hreal t ht ht'))).1.solution.normalized
  intro t ht ht' k _
  rw [hread t (hreal t ht ht')]
  have a := (h.at_level d (ha t (hreal t ht ht'))).1.solution
  have hh : Solution ω (radius (level n/2)) ((t:ℂ) • ((R:ℂ) • cut n f)) (U t) := by
    rw [smul_smul,mul_comm (t:ℂ)]
    exact a
  exact congrFun (coefficient_eq hl.le hh ⟨fun r => (((d.cut_force n).1 r).scale _).1,
    by simp [(d.cut_force n).2]⟩) k

theorem Regime.actual_pref (h : Regime ω τ γ C r) (hw : Irrational ω)
    (hx : ‖x‖ ≤ 1) (hs : 0 ≤ s) {t : ℝ} (ht : RealParameter τ C r (t:ℂ)) (n : ℕ) :
    Jet.unpack s (actual ω r s (t • Fit.pref n x)) =
      branch ω τ C r (Jet.unpack r x) t n := by
  have d : Data r (Jet.unpack r x) := from_unit r x hx
  obtain ⟨hu,hr⟩ := h.at_level d (ht.allowed n)
  refine actual_identify hw (radius_pos (half_pos (level_pos n))).le ?_
    (hr (Complex.conj_ofReal _)) (h.prefix_mem d hs (ht.allowed n)).1
  rw [real_scalar,pref_cut]
  exact hu.solution

theorem Regime.actual_limit (h : Regime ω τ γ C r) (hw : Irrational ω)
    (hx : ‖x‖ ≤ 1) (hs : 0 ≤ s) (hr : s ≤ r)
    (hk : BddAbove (Set.range (Strip.K ω (r-s))))
    {t : ℝ} (ht : RealParameter τ C r (t:ℂ)) :
    Tendsto (fun n => actual ω r s (t • Fit.pref (n+1) x)) atTop
      (𝓝 (actual ω r s (t • x))) := by
  have d : Data r (Jet.unpack r x) := from_unit r x hx
  obtain ⟨v,hv⟩ := h.endpoint d ht
  obtain ⟨ha,hb⟩ := h.equation d ht (by linarith [h.smooth]) hv
  have hu := h.upgrade d ht hw hv hs hr hk
  have he : Jet.unpack s (actual ω r s (t • x)) = v :=
    actual_identify hw le_rfl (by rw [real_scalar]; exact ha) hb hu.1
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply (hu.2.2.comp (tendsto_add_atTop_nat 1)).congr
  intro n
  rw [Jet.unpack_norm s,map_sub,h.actual_pref hw hx hs ht,he]
  rfl

end KAM.I.Shell
