import KAM.I.JacobiWaveZero
import KAM.I.JacobiIdentification

/-! Integration in the last shell parameter using finite Fourier tests. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton
open scoped ComplexConjugate

def phaseTest (w : ℂ) := conj w / ‖w‖

theorem phaseTest_le (w : ℂ) : ‖phaseTest w‖ ≤ 1 := by
  by_cases hw : w = 0
  · simp [hw,phaseTest]
  simp [phaseTest,(norm_pos_iff.mpr hw).ne']

theorem phaseTest_mul (w : ℂ) : phaseTest w * w = (‖w‖:ℂ) := by
  by_cases hw : w = 0
  · simp [hw]
  have hh : (‖w‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne'
  rw [phaseTest,div_mul_eq_mul_div,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ hh]

theorem path_estimate {u : ℂ → Strip.Seq} {B p : ℝ}
    (h : Hol (Metric.ball (0:ℂ) 2) u)
    (hh : ∀ z ∈ Metric.closedBall (0:ℂ) 1,
      Wiener.Mem (Wiener.weight p) (tangent u z) ∧
      Wiener.size (Wiener.weight p) (tangent u z) ≤ B) :
    Wiener.Mem (Wiener.weight p) (u 1 - u 0) ∧
      Wiener.size (Wiener.weight p) (u 1 - u 0) ≤ B := by
  have hb (s : Finset ℤ) : ∑ i ∈ s, Wiener.weight p i * ‖(u 1 - u 0) i‖ ≤ B := by
    let c := fun i => (Wiener.weight p i : ℂ) * phaseTest ((u 1-u 0) i)
    let F := fun z => ∑ i ∈ s, c i * u z i
    let D' := fun z => ∑ i ∈ s, c i * tangent u z i
    have hd (z) (hz : z ∈ Metric.closedBall (0:ℂ) 1) : HasDerivAt F (D' z) z := by
      have hz' := Metric.closedBall_subset_ball (by norm_num : (1:ℝ) < 2) hz
      exact HasDerivAt.fun_sum fun i _ =>
        ((h i).differentiableAt (Metric.isOpen_ball.mem_nhds hz')).hasDerivAt.const_mul (c i)
    have hn (z) (hz : z ∈ Metric.closedBall (0:ℂ) 1) : ‖D' z‖ ≤ B := by
      obtain ⟨hm,hb⟩ := hh z hz
      have ht : Summable (fun k => Wiener.weight p k * ‖tangent u z k‖) := hm
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
        ((ht.sum_le_tsum s (fun i _ => mul_nonneg (Wiener.weight_pos _ i).le
          (norm_nonneg _))).trans hb))
      intro i _
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      dsimp only [c]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Wiener.weight_pos p i)]
      exact mul_le_of_le_one_right (Wiener.weight_pos _ _).le (phaseTest_le _)
    have hx := increment (convex_closedBall _ _) hd hn
      (x := (0:ℂ)) (by simp) (y := (1:ℂ)) (by simp)
    have he : F 1 - F 0 = ((∑ i ∈ s, Wiener.weight p i * ‖(u 1-u 0) i‖ : ℝ):ℂ) := by
      rw [Complex.ofReal_sum]
      unfold F
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_sub,Complex.ofReal_mul]
      dsimp only [c]
      rw [mul_assoc,← Pi.sub_apply,phaseTest_mul]
    rw [he,Complex.norm_real,Real.norm_eq_abs,sub_zero,norm_one,mul_one] at hx
    exact (le_abs_self _).trans hx
  have hs := summable_of_sum_le
    (fun i => mul_nonneg (Wiener.weight_pos p i).le (norm_nonneg _)) hb
  exact ⟨hs,hs.tsum_le_of_sum_le hb⟩

end KAM.I.Shell
