import KAM.I.JacobiWaveData
import KAM.II.Base

/-! Prefix approximation directly from the two-power estimate, before column comparison. -/
noncomputable section
namespace KAM.II
open KAM.I Shell Filter Topology
open Wiener (X proj)
variable {ω τ γ C r s t V z : ℝ} {f : X}

def shellCost (r s : ℝ) := 2 * (|Shell.refined (r-s) r s| + 1)

theorem shellCost_pos (r s : ℝ) : 0 < shellCost r s := by
  unfold shellCost
  positivity

theorem actual_step (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (ht : 0 < t) (hs : t ≤ small τ C r) (hf : ‖f‖ ≤ t)
    (hv : 0 < V) (hz : 0 < z) (hm : Strip.TwoMajorant ω (r-s) (r-s) V z)
    (n : ℕ) (hn : 1 ≤ z * level n) :
    ‖actual ω r s (Fit.pref (n+1) f) - actual ω r s (Fit.pref n f)‖ ≤
      shellCost r s * V * Fit.mass f n := by
  let x := t⁻¹ • f
  have hx : ‖x‖ ≤ 1 := by
    rw [show x = t⁻¹ • f from rfl,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_le_iff₀ ht).mpr (by simpa)
  have hr : RealParameter τ C r (t:ℂ) := ⟨rfl,by simpa [abs_of_pos ht] using hs⟩
  have he (i : ℕ) : Fit.pref i f = t • Fit.pref i x := by
    rw [← map_smul,show t • x = f from smul_inv_smul₀ ht.ne' f]
  have d : Data r (Jet.unpack r x) := from_unit r x hx
  have h₀ : 0 ≤ r-s := by linarith [a.weight]
  have hu := h.change_refined d (hr.allowed n) (θ := 1) (by simp) a.out a.irr hm
    h₀ le_rfl hv hz
  dsimp only at hu
  rw [Complex.norm_real,Real.norm_of_nonneg ht.le,charge_eq,
    show s+(r-s)-r = 0 by ring,Real.rpow_zero,mul_one] at hu
  rw [Jet.unpack_norm s,map_sub,he,he n,h.actual_pref a.irr hx a.out hr,
    h.actual_pref a.irr hx a.out hr]
  refine hu.trans ?_
  have he' : Fit.mass f n = t * Fit.mass x n := by
    unfold Fit.mass
    rw [he,he n,← smul_sub,norm_smul,Real.norm_of_nonneg ht.le]
  rw [he']
  have h₁ : (z * level n)^(-(r-s)) ≤ (1:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn (neg_nonpos.mpr h₀)
  have h₂ : 0 < z * level n := zero_lt_one.trans_le hn
  have h₃ : 0 ≤ Fit.mass x n := norm_nonneg _
  calc
    _ = Shell.refined (r-s) r s * (1+(z*level n)^(-(r-s))) * V * (t*Fit.mass x n) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hv.le
      unfold shellCost
      rw [mul_comm 2]
      exact mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
        (by linarith) (by positivity) (by positivity)

theorem actual_tail (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (ht : 0 < t) (hs : t ≤ small τ C r) (hf : ‖f‖ ≤ t)
    (hv : 0 < V) (hz : 0 < z) (hm : Strip.TwoMajorant ω (r-s) (r-s) V z)
    (n : ℕ) (hn : 1 ≤ z * level n) :
    ‖actual ω r s f - actual ω r s (Fit.pref n f)‖ ≤
      shellCost r s * V * (‖f‖ - ‖Fit.pref n f‖) := by
  let x := t⁻¹ • f
  have hx : ‖x‖ ≤ 1 := by
    rw [show x = t⁻¹ • f from rfl,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_le_iff₀ ht).mpr (by simpa)
  have hr : RealParameter τ C r (t:ℂ) := ⟨rfl,by simpa [abs_of_pos ht] using hs⟩
  have hl := h.actual_limit a.irr hx a.out a.out_le a.bdd hr
  simp_rw [← map_smul,show t • x = f from smul_inv_smul₀ ht.ne' f] at hl
  have bound (j : ℕ) (hj : n ≤ j) :
      ‖actual ω r s (Fit.pref j f) - actual ω r s (Fit.pref n f)‖ ≤
        shellCost r s * V * (‖Fit.pref j f‖ - ‖Fit.pref n f‖) := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have h₁ := actual_step a h ht hs hf hv hz hm i (hn.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hi) hz.le))
      refine (norm_sub_le_norm_sub_add_norm_sub _ (actual ω r s (Fit.pref i f)) _).trans
        ((add_le_add h₁ ih).trans_eq ?_)
      rw [← Fit.mass_add];ring
  apply le_of_tendsto ((hl.sub_const _).norm)
  filter_upwards [eventually_ge_atTop n] with i hi
  exact (bound (i+1) (by omega)).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (Fit.pref_norm _ _) le_rfl) (mul_nonneg (shellCost_pos _ _).le hv.le))

end KAM.II
