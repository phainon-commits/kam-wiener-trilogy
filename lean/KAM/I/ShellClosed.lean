import KAM.I.ShellPhysical

/-! An explicit Lipschitz bound at the origin on the same real chart. -/
noncomputable section
namespace KAM.I.Shell
open Fit Grid Envelope
open Wiener (X)
open Filter Topology

variable {ω τ γ C r s : ℝ}

theorem Regime.origin_bound (h : Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hk : BddAbove (Set.range (Strip.K ω (r-s)))) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 < t → t ≤ small τ C r → t ≤ 1 →
      ∀ x : X, ‖x‖ ≤ 1 → ‖actual ω r s (t • x)‖ ≤ B*t*‖x‖ := by
  have h₀ : H 0 (Strip.K ω (r-s)) = Strip.K ω (r-s) := by funext q; simp [H]
  obtain ⟨B,hB,hd⟩ := h.disk_power hw hs (m := 0) (by rwa [h₀])
  refine ⟨B,hB,?_⟩
  intro t ht ht' ht'' x hx
  have hR : radii τ C r (t/8) t :=
    ⟨by positivity,by linarith,by linarith,ht,ht',ht''⟩
  have hd' := hd hR
  rw [← sub_zero (actual ω r s _)]
  apply telescope (F := fun i => actual ω r s (t • pref i x)) (T := fun _ => (0:X))
    (by rw [show pref 0 x = 0 by rfl,smul_zero,hd'.zero]) (hd'.limit x hx) tendsto_const_nhds
  intro i
  have hL : (1:ℝ) ≤ Fit.size i := Nat.one_le_cast.mpr (Fit.size_pos i)
  have hlt := mul_le_mul_of_nonneg_left hL ht.le
  simpa [Fit.inc,mul_comm,mul_left_comm,mul_assoc] using hd'.high x hx i (by linarith)

theorem Regime.actual_lipschitz_zero (h : Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hk : BddAbove (Set.range (Strip.K ω (r-s)))) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ y : X, ‖y‖ ≤ δ → ‖actual ω r s y‖ ≤ B*‖y‖ := by
  obtain ⟨B,hB,hb⟩ := h.origin_bound hw hs hk
  let δ := min 1 (small τ C r)
  have hd : 0 < δ := lt_min zero_lt_one (small_pos τ h.positive r)
  refine ⟨B,δ,hB,hd,?_⟩
  intro y hy
  have hx : ‖δ⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hd]
    exact (inv_mul_le_iff₀ hd).mpr (by simpa using hy)
  have hh := hb δ hd (min_le_right _ _) (min_le_left _ _) _ hx
  rw [smul_inv_smul₀ hd.ne',norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hd,
    ← mul_assoc,mul_inv_cancel_right₀ hd.ne'] at hh
  exact hh

end KAM.I.Shell
