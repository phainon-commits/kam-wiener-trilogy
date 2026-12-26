import KAM.III.PairLoudProfileInverse

noncomputable section
namespace KAM.III.History.Loud
open Set Filter

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def differences : List E → (E → F) → E → F
  | [], f => f
  | d::ds, f => fun x => differences ds f (x+d)-differences ds f x

/-- A directional form of bounded derivatives through a finite order.
No commutation of directional derivatives is needed for differencing. -/
def BoundedJets : ℕ → ℝ → (E → F) → Prop
  | 0, B, f => ∀ x, ‖f x‖ ≤ B
  | n+1, B, f => (∀ x, ‖f x‖ ≤ B) ∧ Differentiable ℝ f ∧
      ∀ d : E, BoundedJets n (B*‖d‖) (fun x => fderiv ℝ f x d)

theorem differences_along_derivative {f : E → F} (hf : Differentiable ℝ f)
    (d : E) :
    ∀ ds : List E, ∀ x : E, ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => differences ds f (x+u • d))
        (differences ds (fun y => fderiv ℝ f y d) (x+t • d)) t := by
  intro ds
  induction ds with
  | nil =>
    intro x t
    have hline : HasDerivAt (fun u : ℝ => x+u • d) d t := by
      simpa only [id_eq,one_smul] using (((hasDerivAt_id t).smul_const d).const_add x)
    exact (hf (x+t • d)).hasFDerivAt.comp_hasDerivAt t hline
  | cons e ds ih =>
    intro x t
    have ha := ih (x+e) t
    have hb := ih x t
    simpa only [differences,add_right_comm x e,Pi.sub_def] using ha.sub hb

theorem differences_control {f : E → F} {B : ℝ} :
    ∀ ds : List E, BoundedJets ds.length B f →
      ∀ x, ‖differences ds f x‖ ≤ B*(ds.map norm).prod := by
  intro ds
  induction ds generalizing f B with
  | nil =>
    intro h x
    simpa only [differences,List.map_nil,List.prod_nil,mul_one] using h x
  | cons d ds ih =>
    intro h x
    obtain ⟨_,hf,hdir⟩ := h
    let g := fun t : ℝ => differences ds f (x+t • d)
    have hder (t : ℝ) :
        HasDerivAt g (differences ds (fun y => fderiv ℝ f y d) (x+t • d)) t :=
      differences_along_derivative hf d ds x t
    have H := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hder t).hasDerivWithinAt)
      (fun t _ => ih (hdir d) (x+t • d))
      (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
      (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    simpa [g,differences,mul_assoc] using H

end

end KAM.III.History.Loud
