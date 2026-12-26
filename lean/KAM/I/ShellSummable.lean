import KAM.I.ShellConvergence

/-! Summable shell estimates at the endpoint exponent. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton Filter Topology

variable {ω τ γ C r p : ℝ} {f : Strip.Seq} {z : ℂ}

def RealParameter (τ C r : ℝ) (z : ℂ) : Prop := z.im = 0 ∧ ‖z‖ ≤ small τ C r

theorem RealParameter.allowed (hz : RealParameter τ C r z) (n : ℕ) :
    Allowed τ C r n z := .inl ⟨Complex.conj_eq_iff_im.mpr hz.1,hz.2⟩

theorem Regime.next (h : Regime ω τ γ C r) (d : Data r f) (hz : RealParameter τ C r z)
    (n : ℕ) :
    let U := branch ω τ C r f z
    Prefix ω τ C r (level n) ‖z‖ (spent r (n+1) f) (z • cut (n+1) f) (U (n+1)) ∧
    Restart ω τ C r (level n) ‖z‖ (charge r n f) (z • cut (n+1) f) (U n) (U (n+1)) := by
  have hh := h.last d (hz.allowed n) (θ := 1) (by simp)
  unfold Good at hh
  rw [load_one] at hh
  exact hh

theorem Regime.norm_data (h : Regime ω τ γ C r) (d : Data r f) (hz : RealParameter τ C r z)
    (n : ℕ) :
    let U := branch ω τ C r f z
    Mem (radius (level n)) (U n) ∧ U n 0 = 0 ∧
    Mem (radius (level n)) (inc U n) ∧ inc U n 0 = 0 := by
  intro U
  have hu := (h.at_level d (hz.allowed n)).1.solution
  have hv := (h.next d hz n).1.solution
  have ht : radius (level n) ≤ radius (level n/2) :=
    div_le_div_of_nonneg_left (by norm_num) (half_pos (level_pos n)) (by linarith [level_pos n])
  have hm := (hu.mem.restrict ht).1
  exact ⟨hm,hu.normalized,(hv.mem.sub hm).1,sub_eq_zero.mpr
    (hv.normalized.trans hu.normalized.symm)⟩

theorem Regime.converges (h : Regime ω τ γ C r) (d : Data r f) (hz : RealParameter τ C r z)
    (hp : 0 ≤ p) {B : ℝ}
    (hb : ∀ i, Wiener.size (Wiener.weight p) (inc (branch ω τ C r f z) i) ≤
      B * charge r i f) :
    ∃ v, Converges p (branch ω τ C r f z) v := by
  have hm (i) := h.norm_data d hz i
  apply limit_wiener (fun i => (poly_weight hp (level_pos i) (hm i).1 (hm i).2.1).1)
  exact Summable.of_nonneg_of_le (fun i => tsum_nonneg fun k =>
    mul_nonneg (Wiener.weight_pos _ k).le (norm_nonneg _)) hb (d.total.1.mul_left B)

theorem Regime.endpoint (h : Regime ω τ γ C r) (d : Data r f)
    (hz : RealParameter τ C r z) :
    ∃ v, Converges (r - 2*τ) (branch ω τ C r f z) v := by
  have hp : 0 ≤ r - 2*τ := by linarith [h.smooth]
  refine h.converges d hz hp (B := coarse τ C r (r-2*τ) * ‖z‖) ?_
  intro i
  obtain ⟨_,_,hm,h₀⟩ := h.norm_data d hz i
  have hh := (h.next d hz i).2.coarse_le (level_pos i) hp hm h₀
  rw [show r-2*τ+2*τ-r = 0 by ring,Real.rpow_zero,mul_one] at hh
  exact hh

theorem Regime.optimal (h : Regime ω τ γ C r) (d : Data r f)
    (hz : RealParameter τ C r z) (hp : 0 ≤ p) (hr : p ≤ r) (hw : Irrational ω)
    {V : ℝ} (hv : 0 < V) (hm : TwoMajorant ω (r-p) 0 V 1) :
    ∃ v, Converges p (branch ω τ C r f z) v := by
  refine h.converges d hz hp (B := refined (r-p) r p * ‖z‖ * V * 2) ?_
  intro i
  obtain ⟨_,_,hj,h₀⟩ := h.norm_data d hz i
  have hh := (h.next d hz i).2.refined_le (level_ge i) hp hj h₀ hw hm le_rfl
    (sub_nonneg.mpr hr) hv zero_lt_one
  rw [show p+(r-p)-r = 0 by ring,Real.rpow_zero,Real.rpow_zero] at hh
  exact hh.trans_eq (by ring)

end KAM.I.Shell
