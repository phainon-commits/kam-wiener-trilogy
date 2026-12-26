import KAM.II.FixedControl
import KAM.II.ActualRecovery

/-! Both recovery errors have the same fixed-rotation criterion.
The two arithmetic estimates are the inputs to this assembly. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω τ γ r s A : ℝ} {N i j n : ℕ}

open Wiener (X)
namespace Fixed

def Estimate (ω r s : ℝ) (ok : X → Prop) : Prop :=
  ∃ t₀ B : ℝ, 0 < t₀ ∧ 0 < B ∧ ∀ {N : ℕ} (w : Window ω N) {t : ℝ}, 0 < t → t ≤ t₀ →
    t*w.envelope (r-s) t (w.baseWeight r) ≤ B*actualJ ω r s N ok t ∧
    actualJ ω r s N ok t ≤ actualB ω r s N ok t ∧
    actualB ω r s N ok t ≤ B*(t*w.envelope (r-s) t (w.curvature r))

theorem estimates {ok : X → Prop} (h : Estimate ω r s ok) :
    Sandwich ω (r-s) r (fun N => actualJ ω r s N ok) ∧
    Sandwich ω (r-s) r (fun N => actualB ω r s N ok) := by
  obtain ⟨t₀,B,h₀,hB,h⟩ := h
  constructor
  · refine ⟨t₀,B,h₀,hB,?_⟩
    intro N w t ht ht'
    obtain ⟨h₁,h₂,h₃⟩ := h w ht ht'
    exact ⟨h₁,h₂.trans h₃⟩
  · refine ⟨t₀,B,h₀,hB,?_⟩
    intro N w t ht ht'
    obtain ⟨h₁,h₂,h₃⟩ := h w ht ht'
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_left h₂ hB.le),h₃⟩

def Conclusion (hw : Irrational ω) (τ r s : ℝ) (ok : X → Prop) : Prop :=
  let J := LinearLaw ω (r-s) (fun N => actualJ ω r s N ok)
  let Z := LinearLaw ω (r-s) (fun N => actualB ω r s N ok)
  ((J ∨ Z) → test hw (r-s) r) ∧
  ((τ ≤ 2 ∨ 2*τ+2 ≤ r) → test hw (r-s) r → J ∧ Z) ∧
  (2*τ+2 ≤ r → (test hw (r-s) r ↔ smoothTest hw (r-s)))

theorem fixed_of_estimate (a : Assumptions ω τ γ r s)
    {ok : X → Prop} (h : Estimate ω r s ok) : Conclusion a.irr τ r s ok := by
  obtain ⟨hj,hb⟩ := estimates h
  refine ⟨Or.rec (necessary_law a.irr a hj) (necessary_law a.irr a hb),?_,
    smooth_iff a.irr a⟩
  intro hr ht
  have hc := control a.irr a hr ht
  exact ⟨sufficient_law a.irr a hj hc,sufficient_law a.irr a hb hc⟩

end Fixed
end KAM.II
