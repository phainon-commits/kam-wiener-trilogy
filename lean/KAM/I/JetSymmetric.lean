import KAM.I.JetTheorem
import Mathlib.Data.Fintype.Perm

/-! Symmetrization does not change a diagonal, even in degree zero.
Thus the class of competitors in the minimax statement is exactly the
one obtained using symmetric continuous multilinear representatives. -/
noncomputable section
namespace KAM.I.Grid
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}

abbrev Form (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => X) Y

def Symmetric (A : Form X Y n) : Prop :=
  ∀ (v : Fin n → X) (σ : Equiv.Perm (Fin n)), A (fun i => v (σ i)) = A v

def sym (A : Form X Y n) : Form X Y n :=
  (Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), A.domDomCongr σ

theorem sym_apply (A : Form X Y n) (v : Fin n → X) :
    sym A v = (Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin n), A (fun i => v (σ i)) := by
  unfold sym
  rw [smul_apply,sum_apply]
  rfl

theorem symmetric_sym (A : Form X Y n) : Symmetric (sym A) := by
  intro v σ
  rw [sym_apply,sym_apply]
  exact congrArg ((Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => A (fun i => v (τ i))))

theorem sym_diagonal (A : Form X Y n) (x : X) :
    sym A (fun _ => x) = A (fun _ => x) := by
  rw [sym_apply,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by positivity)]

theorem degree_iff_symmetric {P : X → Y} :
    DegreeLE n P ↔ ∃ A : (j : ℕ) → Form X Y j, (∀ j, Symmetric (A j)) ∧
      ∀ x, P x = ∑ j ∈ Finset.range (n+1), A j (fun _ => x) := by
  constructor
  · rintro ⟨A,he⟩
    exact ⟨fun j => sym (A j),fun j => symmetric_sym _,fun x => by
      simp only [sym_diagonal,he]⟩
  · rintro ⟨A,_,he⟩
    exact ⟨A,he⟩

end KAM.I.Grid
