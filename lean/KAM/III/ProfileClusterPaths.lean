import KAM.II.ActualRecovery
import KAM.III.Params

/-! Sharp weighted physical-column bounds imply the corresponding recovery bound. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.II KAM.II.Recovery
open Wiener (X proj)

theorem sharp_path_upper {ω C t U : ℝ} {N : ℕ}
    (a : Assumptions ω 2 1 r 0) (h : Shell.Regime ω 2 1 C r)
    (ht : 0 < t) (hs : t ≤ Shell.small 2 C r) (hU : 0 ≤ U)
    (hColumn : ∀ (i : Hidden N) (x : X), ‖x‖ ≤ t → proj i.L x = x →
      (t-‖proj N x‖)*‖Hidden.v ω r 0 x i‖ ≤ U)
    (f : X) (hf : ‖f‖ ≤ t) :
    ‖Shell.actual ω r 0 f-Shell.actual ω r 0 (proj N f)‖ ≤ U := by
  let g := proj N f
  have hg : ‖g‖ ≤ t := (Wiener.proj_norm N f).trans hf
  by_cases he : ‖g‖ = t
  · have h₀ := Wiener.proj_sum N f
    change ‖g‖+‖f-g‖ = ‖f‖ at h₀
    have heq : f = g := sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (f-g)]))
    change ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ ≤ U
    simpa [heq] using hU
  have hM : 0 < t-‖g‖ := sub_pos.mpr (lt_of_le_of_ne hg he)
  let E := U/(t-‖g‖)
  have hnorm (i : Hidden N) (x : X) (hx : ‖x‖ ≤ t) (hxp : proj i.L x = x)
      (hxg : proj N x = g) : ‖Hidden.v ω r 0 x i‖ ≤ E := by
    have hh := hColumn i x hx hxp
    rw [hxg,mul_comm] at hh
    exact (le_div_iff₀ hM).2 hh
  have hcmp (i : Hidden N) (x : X) (hx : ‖x‖ ≤ t) (hxp : proj i.L x = x)
      (hxg : proj N x = g) :
      ‖Hidden.v ω r 0 x i‖ ≤ max E ‖Hidden.v ω r 0 (proj N x) i‖+0 := by
    rw [add_zero]
    exact (hnorm i x hx hxp hxg).trans (le_max_left _ _)
  obtain ⟨path⟩ := (real_prefix N).path (column_at a h hs)
    (ok:=fun y => y=g) hcmp f ⟨hf,rfl⟩ (actual_limit a h ht hs hf)
  exact path.bound hU (fun i => by
    have hG := (real_prefix N).embed N i.L ((real_prefix N).freq i).le f
    have hI := hnorm i g hg hG (Wiener.proj_idem N f)
    change (t-‖g‖)*(max E ‖Hidden.v ω r 0 g i‖+0) ≤ U
    rw [add_zero,max_eq_left hI]
    dsimp only [E]
    rw [mul_div_cancel₀ _ hM.ne'])

end KAM.III.Profile
