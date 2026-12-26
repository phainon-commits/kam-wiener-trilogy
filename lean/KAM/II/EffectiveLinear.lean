import KAM.II.ColumnGap

/-! The exact linearized operator has a normalized left inverse on arbitrary
mean-zero errors. This is used only in the error proof of the finite iteration. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Strip Newton

def lin (ω : ℝ) (F u e : Strip.Seq) :=
  secondDiff ω e - conv (compose (D F) u) e

variable {ω ρ : ℝ} {F u e b : Strip.Seq}

theorem mem_D (hF : Force F) (r : ℝ) : Mem r (D F) := by
  have he := ((hF.1 (r+1)).derivative zero_lt_one).1
  rwa [add_sub_cancel_right] at he

theorem lin_mem (hp : 0 ≤ ρ) (hF : Force F) (hu : Mem ρ u) (he : Mem ρ e) :
    Mem ρ (lin ω F u e) :=
  ((mem_diff he ω).sub ((compose_bound hu hp (mem_D hF _)).1.product he hp).1).1

theorem diff_eval (he : Mem ρ e) (ω : ℝ) {z : ℂ} (hz : |z.im| ≤ ρ) :
    eval (secondDiff ω e) z = eval e (z+ω) + eval e (z-ω) - 2 * eval e z := by
  have ha := (he.translate_bound ω).1
  have hb := (he.translate_bound (-ω)).1
  rw [secondDiff,(ha.sub he).1.eval_add (hb.sub he).1 hz,ha.eval_sub he hz,
    hb.eval_sub he hz,eval_translate,eval_translate,Complex.ofReal_neg,← sub_eq_add_neg]
  ring

theorem lin_eval (hF : Force F) (hu : Mem ρ u) (he : Mem ρ e) (ω : ℝ)
    {z : ℂ} (hz : |z.im| ≤ ρ) :
    eval (lin ω F u e) z = eval e (z+ω) + eval e (z-ω) - 2 * eval e z -
      eval (D F) (lift u z) * eval e z := by
  have hp := (abs_nonneg _).trans hz
  have ha := (compose_bound hu hp (mem_D hF _)).1
  rw [lin,(mem_diff he ω).eval_sub (ha.product he hp).1 hz,diff_eval he ω hz,
    ha.eval_conv he hz,eval_compose hu (mem_D hF _) hz]
  rfl

theorem lin_left (hω : Irrational ω) (hr : 0 < ρ) (hF : Force F)
    (hu : Solution ω ρ F u) (he : Mem ρ e) (hz : e 0 = 0)
    (hb : Mem ρ b) (ha : conv (jacobi ω u) b = unit) (hn : b 0 ≠ 0) :
    JacobiResponse ω u b (lin ω F u e) = e := by
  have h₁ := mem_slope (hu.deriv.restrict hr.le).1
  have h₂ := (hb.restrict hr.le).1
  have h₃ := (he.restrict hr.le).1
  have h₄ := ((lin_mem (ω:=ω) hr.le hF hu.mem he).restrict hr.le).1
  obtain ⟨w,hw,hv,hq⟩ := to_flux h₁ h₂ ha h₃ h₄ (hu.slope_equation hr hF)
    (fun x => by rw [lin_eval hF hu.mem he ω (by simpa using hr.le),linearized,
      Complex.ofReal_add,Complex.ofReal_sub])
  exact recover_normalized hω h₁ h₂ ha hn hz hw hv hq

end KAM.II.Effective
