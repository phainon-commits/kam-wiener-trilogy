import KAM.II.TransferComparison

/-! Taking the two suprema after comparison of individual residual budgets. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

namespace Window
open Transfer
variable {N : ℕ} {ok : X → Prop} {t : ℝ}
variable (w : Window ω N) (a : Assumptions ω τ γ r s)
    (h : Shell.Regime ω τ γ C r) (ht : 0 < t) (hs : t ≤ Shell.small τ C r)
    (ht' : t ≤ threshold τ γ C r s) (h1 : t ≤ 1) (ho : ok 0)
include a h ht hs ht' h1 ho

theorem lambda_projection :
    actualLambda ω r s N ok t ≤ comparison τ γ r s *
      (w.projection r s ok t + w.envelope (r-s) t (w.baseWeight r)) := by
  have b := (w.columnBounds a h ht hs ok).tests a h ht hs ho
  have he := (w.envelope_pos a t (w.baseWeight r)).le
  have hp := w.rho_projection a h ht hs ok
  have hp' := (a.rho_pos N).le.trans hp
  obtain ⟨i⟩ := (inferInstance : Nonempty (Hidden N))
  apply csSup_le (show (Recovery.scores (Hidden.v (N:=N) ω r s) (proj N) ok t).Nonempty from
    ⟨_,0,i,b.zero,rfl⟩)
  rintro _ ⟨g,j,hg,rfl⟩
  have hw : 0 ≤ 1-‖g‖/t := sub_nonneg.mpr ((div_le_one ht).mpr hg.1)
  have hw' := sub_le_self (1:ℝ) (div_nonneg (norm_nonneg g) ht.le)
  have hl : 0 < (j.L:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.high)
  by_cases hr : w.InRange (r-s) j.L
  · have hm := largest a h hr hg.1 hs hg.2.2
    have hu := (w.transfer a h hr hg.1 hs ht' hg.2.2 hm).fine j.z j.unit
    have hf := largestFactor_pos τ γ r s
    have hc := w.mixed a ht h1 hr hf.le
    have hd := w.le_projection a h ht hs hg j.high (by have := hr.hi; omega)
    have hg' := gain_pos w.Ppos w.Qpos hl (r-s)
    rw [mul_assoc (1-‖g‖/t)] at hd
    rw [show ∀ A B S R : ℝ, A * B * (S+1+R) = A*(B*S+B*(1+R)) from
      fun _ _ _ _ => by ring] at hu
    exact compare_point hp' he (factor_pos γ r a.out).le (mixing_pos τ γ r s).le
      (comparison_in τ γ r s) hw hw' hu (hd.trans (by linarith)) (by positivity) hc
  have hc := w.weighted_each a h (Nat.zero_lt_of_lt j.high) (hg.1.trans hs)
    (observed_embed hg.2.2 j) j.unit
  have hb := (w.outside a j.high hr).1
  have hd := w.budget_pos a hl
  rw [mul_assoc] at hc
  refine (mul_le_of_le_one_left (norm_nonneg _) hw').trans (hc.trans ?_)
  refine (mul_le_mul (le_abs_self _) hb (by positivity) (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (comparison_each _ _ _ _) (hp.trans (le_add_of_nonneg_right he))
    (a.rho_pos N).le (comparison_pos _ _ _ _).le

theorem projection_lambda :
    w.projection r s ok t ≤ comparison τ γ r s *
      (actualLambda ω r s N ok t + w.envelope (r-s) t (w.baseWeight r)) := by
  have b := (w.columnBounds a h ht hs ok).tests a h ht hs ho
  have he := (w.envelope_pos a t (w.baseWeight r)).le
  have hp : rho ω (r-s) N ≤ actualLambda ω r s N ok t := b.rho_le
  have hp' := (a.rho_pos N).le.trans hp
  have hd := hp.trans (le_add_of_nonneg_right he)
  apply w.projection_le (hd.trans (le_mul_of_one_le_left
    (add_nonneg hp' he) (comparison_one _ _ _ _)))
  intro g L hg hL _
  have hw : 0 ≤ 1-‖g‖/t := sub_nonneg.mpr ((div_le_one ht).mpr hg.1)
  have hw' := sub_le_self (1:ℝ) (div_nonneg (norm_nonneg g) ht.le)
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hL)
  have hg' := gain_pos w.Ppos w.Qpos hl (r-s)
  by_cases hr : w.InRange (r-s) L
  · have hm := largest a h hr hg.1 hs hg.2.2
    have hu := (w.transfer a h hr hg.1 hs ht' hg.2.2 hm).lower
    have hf := largestFactor_pos τ γ r s
    have hc := w.mixed a ht h1 hr hf.le
    rw [mul_assoc]
    refine compare_point hp' he (factor_pos γ r a.out).le (mixing_pos τ γ r s).le
      (comparison_in τ γ r s) hw hw' hu ?_ (by positivity) hc
    rw [mul_add,two_mul]
    exact add_le_add (b.le_Lambda hg ⟨L,hL,1,norm_one⟩)
      (b.le_Lambda hg ⟨L,hL,Complex.I,Complex.norm_I⟩)
  have hc := w.projected_count a h hs hg.1 hg.2.2 hL
  have hb := (w.outside a hL hr).2
  exact (mul_le_mul (mul_le_of_le_one_left hg'.le hw') hc (proj_nn _ _ _) hg'.le).trans
    (hb.trans (mul_le_mul (comparison_out _ _ _ _) hd (a.rho_pos N).le
      (comparison_pos _ _ _ _).le))

end Window
end KAM.II
