import KAM.II.ArithmeticBounds
import KAM.II.FixedClass

/-! The fixed-rotation and class tests use the same two bounds on the
nonlinear risks. Their constants are independent of the particular rotation. -/
noncomputable section
namespace KAM.II
open I
open Wiener (X)

variable {ω τ γ r s : ℝ}

theorem uniform_estimate (ht : 1 ≤ τ) (hg : 0 < γ) (hr : 2*τ+1 ≤ r) (hs : 0 ≤ s) :
    UniformEstimate τ γ r s := by
  obtain ⟨t₀,C,U,D,h₀,_,_,ha⟩ := arithmetic_common ht hg hr hs
  refine ⟨t₀,_,h₀,boundCost_pos τ γ r s U D,?_⟩
  intro ω a N w t h₁ h₂
  exact (ha a h₁ h₂).base_bound w (ok := fun _ => True) (fun _ _ => trivial)

theorem fixed_estimate (a : Assumptions ω τ γ r s) {ok : X → Prop}
    (ho : ∀ g, Sparse 1 g → ok g) : Fixed.Estimate ω r s ok := by
  obtain ⟨t₀,C,U,D,h₀,_,_,ha⟩ := arithmetic_common a.tau a.pos a.regular a.out
  refine ⟨t₀,_,h₀,boundCost_pos τ γ r s U D,?_⟩
  intro N w t h₁ h₂
  exact (ha a h₁ h₂).base_bound w ho

theorem th_fixed (a : Assumptions ω τ γ r s) :
    Fixed.Conclusion a.irr τ r s (fun _ => True) :=
  Fixed.fixed_of_estimate a (fixed_estimate a (fun _ _ => trivial))

theorem th_proj_sparse (ht : 1 ≤ τ) (hg : 0 < γ) (hr : 2*τ+1 ≤ r) (hs : 0 ≤ s) :
    ∃ t₀ R : ℝ, 0 < t₀ ∧ 0 < R ∧ ∀ {ω : ℝ}, Assumptions ω τ γ r s →
      ∀ {N : ℕ} (w : Window ω N) {t : ℝ}, 0 < t → t ≤ t₀ →
      let law := fun ok : X → Prop =>
        ComparisonAt ω r s N ok t R (w.projection r s ok t) (w.projection r s ok t)
      law (fun _ => True) ∧ ∀ m : ℕ, 1 ≤ m → law (Sparse m) := by
  obtain ⟨t₀,R,h₀,hR,h⟩ := th_proj ht hg hr hs
  refine ⟨t₀,R,h₀,hR,?_⟩
  intro ω a N w t h₁ h₂
  refine ⟨h a w h₁ h₂ _ (fun _ _ => trivial),?_⟩
  intro m hm
  apply h a w h₁ h₂
  rintro g ⟨S,hS,he⟩
  exact ⟨S,hS.trans hm,he⟩

end KAM.II
