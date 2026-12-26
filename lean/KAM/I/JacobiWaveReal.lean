import KAM.I.JacobiWaveData

/-! Closed-ball identification for the map appearing in the disk estimates. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton Filter Topology
open Wiener (X)

variable {ω τ γ C r s : ℝ} {x : X}

theorem Regime.closed_ball (h : Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hk : BddAbove (Set.range (Strip.K ω (r-s))))
    (hx : ‖x‖ ≤ small τ C r) :
    let u := Jet.unpack s (actual ω r s x)
    Solution ω 0 (Jet.unpack r x) u ∧ RealSeq u ∧
      StrictMono (realLift u) ∧ Continuous (deriv (realLift u)) ∧
      (∀ t, 15/16 ≤ deriv (realLift u) t) ∧
      LiftSolution ω (realForce (Jet.unpack r x)) (realLift u) ∧
      ∀ H, LiftSolution ω (realForce (Jet.unpack r x)) H → H = realLift u := by
  let t := small τ C r
  have ht : 0 < t := small_pos τ h.positive r
  have hz : RealParameter τ C r (t:ℂ) := ⟨rfl,by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]⟩
  let y := t⁻¹ • x
  have hy : ‖y‖ ≤ 1 := by
    rw [show y = t⁻¹ • x by rfl,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos ht]
    exact (inv_mul_le_iff₀ ht).mpr (by simpa using hx)
  have d : Data r (Jet.unpack r y) := from_unit r y hy
  obtain ⟨v,hv⟩ := h.endpoint d hz
  obtain ⟨hs₀,hv₀⟩ := h.equation d hz (by linarith [h.smooth]) hv
  have he : t • y = x := smul_inv_smul₀ ht.ne' x
  rw [← real_scalar,he] at hs₀
  have hu := h.upgrade d hz hw hv hs (by linarith [K_exponent hw hk]) hk
  dsimp only
  rw [actual_identify hw le_rfl hs₀ hv₀ hu.1]
  obtain ⟨hm,hc⟩ := axis_increasing hs₀
  have ha := axis_solution hs₀ hv₀
  refine ⟨hs₀,hv₀,hm,hc,?_,ha,fun _ => LiftSolution.unique hw ha hm⟩
  intro z
  rw [(axis_lift_deriv hs₀ z).deriv]
  have hb := (Complex.abs_re_le_norm _).trans
    ((hs₀.deriv.eval_bound (z := z) (by simp)).trans hs₀.small)
  linarith [(abs_le.mp hb).1]

end KAM.I.Shell
