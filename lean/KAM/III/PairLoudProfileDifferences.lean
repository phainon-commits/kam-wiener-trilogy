import KAM.III.PairLoudUniformJets

noncomputable section
namespace KAM.III.History.Loud
open Set

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def profileStep (v : E) (f : E → F) (x : E) : F := f (x+v)-f x

def profileSecond (v : E) (f : E → F) (x : E) : F := f (x+v)+f (x-v)-2 • f x

theorem profileStep_differentiable {f : E → F} (hf : Differentiable ℝ f) (v : E) :
    Differentiable ℝ (profileStep v f) :=
  (hf.comp (differentiable_id.add_const _)).sub hf

theorem profileStep_commute {f : E → F} (hf : Differentiable ℝ f) (v d : E) (x : E) :
    fderiv ℝ (profileStep v f) x d = profileStep v (fun y => fderiv ℝ f y d) x := by
  have H := (hf (x+v)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const v)
  have hh := (H.sub (hf x).hasFDerivAt).fderiv
  unfold profileStep
  simpa only [Function.comp_def,ContinuousLinearMap.comp_id,id_eq,Pi.sub_def,sub_apply]
    using congrArg (· d) hh

theorem BoundedJets.step {f : E → F} {B : ℝ} {n : ℕ}
    (hf : BoundedJets (n+1) B f) (v : E) : BoundedJets n (B*‖v‖) (profileStep v f) := by
  have h₀ {g : E → F} {C : ℝ} (h : BoundedJets 1 C g) : ∀ x, ‖profileStep v g x‖ ≤ C*‖v‖ := fun x => by
    have H := differences_control [v] h x
    simpa only [differences,profileStep,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using H
  induction n generalizing f B with
  | zero => exact h₀ hf
  | succ n ih =>
    refine ⟨h₀ (hf.order (by omega)),profileStep_differentiable hf.2.1 v,fun d => ?_⟩
    have h := ih (hf.2.2 d)
    rw [show (fun x => fderiv ℝ (profileStep v f) x d) =
      profileStep v (fun x => fderiv ℝ f x d) from funext (profileStep_commute hf.2.1 v d)]
    rwa [show B*‖v‖*‖d‖=B*‖d‖*‖v‖ by ring]

theorem BoundedJets.second {f : E → F} {B : ℝ} {n : ℕ}
    (hf : BoundedJets (n+2) B f) (v : E) : BoundedJets n (B*‖v‖^2) (profileSecond v f) := by
  have h := (hf.step v).step (-v)
  have he : -(profileStep (-v) (profileStep v f))=profileSecond v f := by
    funext x
    simp only [profileStep,profileSecond,Pi.neg_apply,← sub_eq_add_neg,sub_add_cancel,two_smul]
    abel
  rw [← he,pow_two]
  simpa only [norm_neg,mul_assoc] using h.neg

end

end KAM.III.History.Loud
