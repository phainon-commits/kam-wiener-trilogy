import KAM.II.SingletonScalar
import KAM.II.TransferProjectionLaw

/-! All analytic requirements at a common positive radius. -/
noncomputable section
namespace KAM.II
open I I.Strip
open Wiener (X proj)

structure ArithmeticRegime (ω τ γ C r s t U D : ℝ) : Prop where
  data : Assumptions ω τ γ r s
  regime : Shell.Regime ω τ γ C r
  pos : 0 < t
  one : t ≤ 1
  small : t ≤ Shell.small τ C r
  threshold : t ≤ Transfer.threshold τ γ C r s
  uniform : Window.uniformCost τ γ C r s * t ≤ 1/2
  up : 0 < U
  pick : 0 < D
  absorb : absorption τ γ C r s U D * t ≤ 1/2
  pure : PureLaws ω r s t U D

variable {ω τ γ C r s t U D : ℝ} {N L : ℕ}
variable {ok : X → Prop} {f : X}

namespace ArithmeticRegime
variable (a : ArithmeticRegime ω τ γ C r s t U D) (w : Window ω N)

include a w

theorem baseline (ho : ok 0) : rho ω (r-s) N ≤ actualLambda ω r s N ok t :=
  ((w.columnBounds a.data a.regime a.pos a.small ok).tests
    a.data a.regime a.pos a.small ho).rho_le

theorem costs (ho : ok 0) :
    t*actualLambda ω r s N ok t ≤ 2*actualJ ω r s N ok t ∧
    actualJ ω r s N ok t ≤ actualB ω r s N ok t ∧
    actualB ω r s N ok t ≤ 2*(t*actualLambda ω r s N ok t) := by
  obtain ⟨hl,hm,hu⟩ := (w.columnBounds a.data a.regime a.pos a.small ok).recovery
    a.data a.regime a.pos a.small ho
  have hp := a.data.rho_pos N
  have ht := a.pos
  have he := mul_le_mul_of_nonneg_right a.uniform (mul_pos ht hp).le
  have hf := mul_le_mul_of_nonneg_left (a.baseline w ho) ht.le
  exact ⟨by linarith only [hl,hf,he],hm,by linarith only [hu,hf,he,mul_pos ht hp]⟩

theorem test_pair (ho : ok 0) (hf : ok f) (hn : ‖f‖ = t/2) (hp : proj N f = f)
    (hl : N < L) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖column ω r s f (cosine L z hz)‖ ≤ 2*actualLambda ω r s N ok t := by
  have ht := a.pos
  have hg : Recovery.observed (proj N) ok t f := ⟨by linarith,hf,hp⟩
  have hu := ((w.columnBounds a.data a.regime ht a.small ok).tests
    a.data a.regime ht a.small ho).le_Lambda hg ⟨L,hl,z,hz⟩
  change (1-‖f‖/t) * ‖column ω r s f (cosine L z hz)‖ ≤ actualLambda ω r s N ok t at hu
  rw [hn,show t/2/t=1/2 by field_simp] at hu
  linarith only [hu]

omit w in
theorem cap_tests {B : ℝ} (ho : ok 0)
    (h : ∀ g, Recovery.observed (proj N) ok t g → ∀ i : Hidden N,
      ‖Hidden.v ω r s g i‖ ≤ B) :
    actualLambda ω r s N ok t ≤ B := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (Hidden N))
  have hz : Recovery.observed (proj N) ok t 0 := ⟨by simpa using a.pos.le,ho,map_zero _⟩
  apply csSup_le (show (Recovery.scores (Hidden.v (N := N) ω r s) (proj N) ok t).Nonempty
    from ⟨_,0,i₀,hz,rfl⟩)
  rintro _ ⟨g,i,hg,rfl⟩
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _
    (div_nonneg (norm_nonneg g) a.pos.le))).trans (h g hg i)

end ArithmeticRegime
end KAM.II
