import KAM.II.LiftPrefix
import KAM.I.JacobiWave

/-! Real-axis size and distance of the transported exponentials. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

variable {u v : Strip.Seq} {ρ : ℝ}

theorem real_lift_im (hu : RealSeq u) (x : ℝ) : (Newton.lift u x).im = 0 := by
  have h := congrArg Complex.im (hu.eval_real x)
  simpa [Newton.lift] using h.symm

theorem carrier_axis (hu : Mem ρ u) (hr : RealSeq u) (hp : 0 ≤ ρ) (L : ℕ) :
    Mem 0 (carrier (L:ℤ) u) ∧ ∀ x : ℝ, ‖eval (carrier (L:ℤ) u) x‖ = 1 := by
  refine ⟨((mem_carrier hu hp _).restrict hp).1,?_⟩
  intro x
  rw [eval_carrier hu _ (by simpa using hp),Newton.lift,← hr.eval_real x,← Complex.ofReal_add]
  exact wave_real _ _

theorem carrier_distance (hu : Mem ρ u) (hv : Mem ρ v) (hur : RealSeq u) (hvr : RealSeq v)
    (hp : 0 ≤ ρ) (L : ℕ) (x : ℝ) :
    ‖eval (carrier (L:ℤ) u) x - eval (carrier (L:ℤ) v) x‖ ≤
      2*Real.pi*L * size ρ (u-v) := by
  have hz : |(x:ℂ).im| ≤ ρ := by simpa using hp
  rw [eval_carrier hu _ hz,eval_carrier hv _ hz]
  let p := (L:ℤ)
  have hd (w : ℂ) (_ : w ∈ tube 0) :
      HasDerivAt (wave p) (wave p w * mode p) w := by
    simpa only [wave,mul_one] using! ((hasDerivAt_id' w).const_mul (mode p)).cexp
  have hb (w : ℂ) (hw : w ∈ tube 0) :
      ‖wave p w * mode p‖ ≤ 2*Real.pi*L := by
    rw [norm_mul]
    have he := wave_norm hw p
    simp [weight] at he
    apply (mul_le_mul_of_nonneg_right he (norm_nonneg (mode p))).trans
    simp [norm_mode,p]
  have hm (w : Strip.Seq) (hw : RealSeq w) : Newton.lift w x ∈ tube 0 := by
    change |(Newton.lift w x).im| ≤ 0
    rw [real_lift_im hw,abs_zero]
  apply (increment (tube_convex 0) hd hb (hm v hvr) (hm u hur)).trans
  unfold Newton.lift
  rw [add_sub_add_left_eq_sub,← hu.eval_sub hv hz]
  exact mul_le_mul_of_nonneg_left ((hu.sub hv).1.eval_bound hz) (by positivity)

end KAM.II
