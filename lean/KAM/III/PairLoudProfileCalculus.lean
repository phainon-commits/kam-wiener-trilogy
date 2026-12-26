import KAM.III.PairLoudProfileRule

noncomputable section
namespace KAM.III.History.Loud

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem BoundedJets.norm {f : E → F} {B : ℝ} {n : ℕ} (h : BoundedJets n B f) :
    ∀ x, ‖f x‖ ≤ B := by
  cases n
  · exact h
  · exact h.1

theorem BoundedJets.monoConst {f : E → F} {B C : ℝ} {n : ℕ}
    (h : BoundedJets n B f) (hBC : B ≤ C) : BoundedJets n C f := by
  induction n generalizing f B C with
  | zero => exact fun x => (h x).trans hBC
  | succ n ih =>
    exact ⟨fun x => (h.1 x).trans hBC,h.2.1,fun v =>
      ih (h.2.2 v) (mul_le_mul_of_nonneg_right hBC (norm_nonneg _))⟩

theorem BoundedJets.add {f g : E → F} {B C : ℝ} {n : ℕ}
    (h₁ : BoundedJets n B f) (h₂ : BoundedJets n C g) : BoundedJets n (B+C) (f+g) := by
  induction n generalizing f g B C with
  | zero => exact fun x => (norm_add_le _ _).trans (add_le_add (h₁ x) (h₂ x))
  | succ n ih =>
    refine ⟨fun x => (norm_add_le _ _).trans (add_le_add (h₁.1 x) (h₂.1 x)),
      h₁.2.1.add h₂.2.1,fun v => ?_⟩
    have heq : (fun x => fderiv ℝ (f+g) x v) =
        (fun x => fderiv ℝ f x v)+(fun x => fderiv ℝ g x v) := by
      funext x
      simp [fderiv_add (h₁.2.1 x) (h₂.2.1 x)]
    rw [heq,add_mul]
    exact ih (h₁.2.2 v) (h₂.2.2 v)

theorem BoundedJets.neg {f : E → F} {B : ℝ} {n : ℕ}
    (h : BoundedJets n B f) : BoundedJets n B (-f) := by
  induction n generalizing f B with
  | zero => exact fun x => by simpa only [Pi.neg_apply,norm_neg] using h x
  | succ n ih =>
    refine ⟨fun x => by simpa only [Pi.neg_apply,norm_neg] using h.1 x,h.2.1.neg,fun v => ?_⟩
    have heq : (fun x => fderiv ℝ (-f) x v) = -(fun x => fderiv ℝ f x v) := by
      funext x
      simp only [fderiv_neg,neg_apply,Pi.neg_apply]
    rw [heq]
    exact ih (h.2.2 v)

theorem BoundedJets.sub {f g : E → F} {B C : ℝ} {n : ℕ}
    (h₁ : BoundedJets n B f) (h₂ : BoundedJets n C g) :
    BoundedJets n (B+C) (f-g) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

theorem BoundedJets.translate {f : E → F} {B : ℝ} {n : ℕ}
    (h : BoundedJets n B f) (u : E) : BoundedJets n B (fun x => f (x+u)) := by
  induction n generalizing f B with
  | zero => exact fun x => h (x+u)
  | succ n ih =>
    refine ⟨fun x => h.1 (x+u),h.2.1.comp (differentiable_id.add_const _),fun v => ?_⟩
    have heq : (fun x => fderiv ℝ (fun y => f (y+u)) x v) =
        (fun x => fderiv ℝ f (x+u) v) := by
      funext x
      have H := (h.2.1 (x+u)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const u)
      simpa only [Function.comp_def,ContinuousLinearMap.comp_id,id_eq] using congrArg (· v) H.fderiv
    rw [heq]
    exact ih (h.2.2 v)

end

end KAM.III.History.Loud
