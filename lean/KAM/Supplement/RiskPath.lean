import KAM.II.ActualRecovery
import KAM.Supplement.Defs

/-! An observation predicate is preserved throughout the physical tail path. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.II KAM.II.Recovery KAM.III
open Wiener (X proj)

theorem filtered_path_upper {ω γ C t U : ℝ} {N : ℕ} {ok : X → Prop}
    (a : Assumptions ω 2 γ r 0) (h : Shell.Regime ω 2 γ C r)
    (ht : 0 < t) (hs : t ≤ Shell.small 2 C r) (hU : 0 ≤ U)
    (hColumn : ∀ (i : Hidden N) (x : X), ‖x‖ ≤ t → proj i.L x = x → ok (proj N x) →
      (t-‖proj N x‖)*‖Hidden.v ω r 0 x i‖ ≤ U)
    (f : X) (hf : ‖f‖ ≤ t) (ho : ok (proj N f)) :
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
    have hh := hColumn i x hx hxp (by rw [hxg]; exact ho)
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


variable {P Q : ℕ} {ω γ C x : ℝ} {ok : X → Prop}

theorem rad_pos (hp : 0 < P) : 0 < rad P :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp) _

theorem scale_pos (hp : 0 < P) (hq : 0 < Q) : 0 < scale P Q := by
  have := rad_pos hp
  unfold scale
  positivity

def coverage (ω : ℝ) (P Q : ℕ) (ok : X → Prop) (x : ℝ) : Prop :=
  ∀ f : X, ‖f‖ ≤ rad P → ok (proj (cut P) f) →
    ‖Shell.actual ω r 0 f - Shell.actual ω r 0 (proj (cut P) f)‖ ≤ scale P Q * x

def columns (ω : ℝ) (P Q : ℕ) (ok : X → Prop) (x : ℝ) : Prop :=
  ∀ (i : Hidden (cut P)) (f : X), ‖f‖ ≤ rad P → proj i.L f = f → ok (proj (cut P) f) →
    4*Real.pi^2*‖Hidden.v ω r 0 f i‖ ≤ (Q:ℝ)^(2-r)*x

theorem coverage_of_columns (a : Assumptions ω 2 γ r 0) (h : Shell.Regime ω 2 γ C r)
    (hp : 0 < P) (hq : 0 < Q) (hs : rad P ≤ Shell.small 2 C r) (hx : 0 ≤ x)
    (hb : columns ω P Q ok x) : coverage ω P Q ok x := by
  apply filtered_path_upper a h (rad_pos hp) hs (mul_nonneg (scale_pos hp hq).le hx)
  intro i f hf he ho
  have hr := (rad_pos hp).le
  have hk : 0 < 4*Real.pi^2 := by positivity
  refine (mul_le_mul_of_nonneg_right (sub_le_self _ (norm_nonneg _)) (norm_nonneg _)).trans ?_
  calc
    _ ≤ rad P * ((Q:ℝ)^(2-r)*x/(4*Real.pi^2)) := by
      apply mul_le_mul_of_nonneg_left _ hr
      rw [le_div_iff₀ hk, mul_comm]
      exact hb i f hf he ho
    _ = _ := by unfold scale; ring

end KAM.Supplement
