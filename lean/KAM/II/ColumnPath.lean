import KAM.II.ColumnBounds
import KAM.I.JacobiWavePath
import KAM.II.RealPrefix
import KAM.II.WindowSingle

/-! A strip estimate along a real segment by finite Fourier tests. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

theorem strip_path {u v : ℝ → Strip.Seq} {B t ρ : ℝ}
    (h : ∀ z ∈ Set.Icc (-|t|) |t|, ∀ i, HasDerivAt (fun y => u y i) (v z i) z)
    (hh : ∀ z ∈ Set.Icc (-|t|) |t|, Mem ρ (v z) ∧ size ρ (v z) ≤ B) :
    Mem ρ (u t - u 0) ∧ size ρ (u t - u 0) ≤ B * |t| := by
  have hb (s : Finset ℤ) : ∑ i ∈ s, weight ρ i * ‖(u t - u 0) i‖ ≤ B * |t| := by
    let c := fun i => (weight ρ i : ℂ) * Shell.phaseTest ((u t-u 0) i)
    let F := fun z => ∑ i ∈ s, c i * u z i
    let D' := fun z => ∑ i ∈ s, c i * v z i
    have hd (z) (hz : z ∈ Set.Icc (-|t|) |t|) : HasDerivAt F (D' z) z := by
      exact HasDerivAt.fun_sum fun i _ => (h z hz i).const_mul (c i)
    have hn (z) (hz : z ∈ Set.Icc (-|t|) |t|) : ‖D' z‖ ≤ B := by
      obtain ⟨hm,hb⟩ := hh z hz
      have ht : Summable (fun k => weight ρ k * ‖v z k‖) := hm
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
        ((ht.sum_le_tsum s (fun i _ => mul_nonneg (weight_pos ρ i).le
          (norm_nonneg _))).trans hb))
      intro i _
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      dsimp only [c]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (weight_pos ρ i)]
      exact mul_le_of_le_one_right (weight_pos _ _).le (Shell.phaseTest_le _)
    have hx := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hd z hz).hasDerivWithinAt) hn
      (x := (0:ℝ)) ⟨by simp,by simp⟩ (y := t) ⟨neg_abs_le t,le_abs_self t⟩
    have he : F t - F 0 = ((∑ i ∈ s, weight ρ i * ‖(u t-u 0) i‖ : ℝ):ℂ) := by
      rw [Complex.ofReal_sum]
      unfold F
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_sub,Complex.ofReal_mul]
      dsimp only [c]
      rw [mul_assoc,← Pi.sub_apply,Shell.phaseTest_mul]
    rw [he,Complex.norm_real,Real.norm_eq_abs,sub_zero,Real.norm_eq_abs] at hx
    exact (le_abs_self _).trans hx
  have hs := summable_of_sum_le
    (fun i => mul_nonneg (weight_pos ρ i).le (norm_nonneg _)) hb
  exact ⟨hs,hs.tsum_le_of_sum_le hb⟩


end KAM.II
