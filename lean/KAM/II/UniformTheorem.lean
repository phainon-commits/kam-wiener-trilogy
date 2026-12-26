import KAM.II.UniformLimit
import KAM.II.PrefixTheorem

/-! The uniform two-sided formula. Both constants precede the
rotation, the observation set, the cutoff, and the radius. -/
noncomputable section
namespace KAM.II
open KAM.I
open Wiener (X proj)
open Window (uniformCost uniformCost_pos)

def mainTerm (ω r s : ℝ) (N : ℕ) (ok : X → Prop) (t D v : ℝ) : Prop :=
  t*v-D*t^2*rho ω (r-s) N ≤ actualJ ω r s N ok t ∧
  actualJ ω r s N ok t ≤ actualB ω r s N ok t ∧
  actualB ω r s N ok t ≤ t*v+D*t^2*rho ω (r-s) N

theorem th_uniform {τ γ : ℝ} (hτ : 1 ≤ τ) (hg : 0 < γ) (r s : ℝ) :
    ∃ D t₀ : ℝ, 0 < D ∧ 0 < t₀ ∧
      ∀ {ω : ℝ}, Assumptions ω τ γ r s → ∀ {N : ℕ} (w : Window ω N)
        (ok : X → Prop), ok 0 → ∀ {t : ℝ}, 0 < t → t ≤ t₀ →
        mainTerm ω r s N ok t D (actualLambda ω r s N ok t) ∧
        mainTerm ω r s N ok t (2*D)
          (actualLimited ω r s N ok t (fun i => (i.L:ℝ) ≤ w.limit (r-s) t)) ∧
        actualB ω r s N ok t ≤ (1+4*D*t)*actualJ ω r s N ok t := by
  obtain ⟨C,_,hc,hreg⟩ := common_regime hτ hg r
  have hd := uniformCost_pos τ γ C r s
  refine ⟨uniformCost τ γ C r s,
    min (Shell.small τ C r) (min 1 ((1/2)/uniformCost τ γ C r s)),hd,by positivity,?_⟩
  intro ω h N w ok ho t ht hu
  obtain ⟨hs,hi⟩ := le_min_iff.mp hu
  obtain ⟨h1,h2⟩ := le_min_iff.mp hi
  have a := hreg h
  have b := w.columnBounds h a ht hs ok
  refine ⟨b.recovery h a ht hs ho,b.cutoff h a ht hs ho _ ?_,
    b.relative h a ht hs ho ((le_div_iff₀' hd).mp h2)⟩
  intro g hg i hi
  exact w.large h a ht hs h1 hg.1 hg.2.2 i (le_of_not_ge hi)

end KAM.II
