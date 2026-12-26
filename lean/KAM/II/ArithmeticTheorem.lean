import KAM.II.ArithmeticBounds
import KAM.II.ArithmeticDenominator

/-! The arithmetic theorem for the actual nonlinear recovery problem.
The same radius and constants work for all cutoffs including zero. -/
noncomputable section
namespace KAM.II
open I I.Strip

variable {ω τ γ r s t B R : ℝ} {N : ℕ}

structure ArithmeticBounds (a : Assumptions ω τ γ r s) (w : Window ω N) (t B R : ℝ) : Prop where
  singleton : ∀ q : ℕ, 0 < q → q ≤ N →
    let E := w.envelope (r-s) t (singletonWeight ω r w.P q)
    ComparisonAt ω r s N (OneMode q) t B E E
  sparse : let E := w.envelope (r-s) t (singleMaximum ω r w.P N)
    ComparisonAt ω r s N (Sparse 1) t B E E
  all : ComparisonAt ω r s N (fun _ => True) t B
    (w.envelope (r-s) t (singleMaximum ω r w.P N))
    (w.envelope (r-s) t (w.curvature r))
  smooth : 2*τ+2 ≤ r →
    let E := w.envelope (r-s) t 1
    ComparisonAt ω r s N (fun _ => True) t B E E
  firstList :
    let E := w.envelope (r-s) t (singleMaximum ω r w.P N)
    let F := w.envelope (r-s) t (strictMaximum a.irr r w.P N)
    E ≤ R*F ∧ F ≤ R*E
  secondList :
    let E := w.envelope (r-s) t (w.curvature r)
    let F := w.envelope (r-s) t (strictMaximum a.irr r 0 w.P)
    E ≤ F ∧ F ≤ (1+2*Real.pi)*E

theorem th_gcd (ht : 1 ≤ τ) (hg : 0 < γ) (hr : 2*τ+1 ≤ r) (hs : 0 ≤ s) :
    ∃ t₀ B R : ℝ, 0 < t₀ ∧ 0 < B ∧ 0 < R ∧ ∀ {ω : ℝ}
      (a : Assumptions ω τ γ r s) {N : ℕ} (w : Window ω N) {t : ℝ},
      0 < t → t ≤ t₀ → ArithmeticBounds a w t B R := by
  obtain ⟨t₀,C,U,D,h₀,_,_,ha⟩ := arithmetic_common ht hg hr hs
  obtain ⟨R,hR,hd⟩ := gcd_reduction τ γ r s
  refine ⟨t₀,_,R,h₀,boundCost_pos τ γ r s U D,hR,?_⟩
  intro ω a N w t h₁ h₂
  have h := ha a h₁ h₂
  refine ⟨fun _ hq hn => h.single_bound w hq hn,h.sparse w,
    h.unrestricted w (fun _ _ => trivial),h.smooth w (fun _ _ => trivial),?_,
    GcdReduce.curvature_envelope a w h₁⟩
  simpa only [GcdReduce.prune] using hd a w h₁ h.one

end KAM.II
