import KAM.I.FormalKernelCutoff
import KAM.I.WienerReal
import KAM.I.JetTheorem

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

noncomputable def realKernelForm {n : ℕ} {τ s ω γ : ℝ}
    (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hγ : 0 < γ) (hd : Strip.dioph ω τ γ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Wiener.X) Wiener.X :=
  let F := Classical.choose ((Classical.choose_spec
    (weightedKernelMultilinear_extension (n := n) hτ hs)).2 hγ hd)
  let G := (F.restrictScalars ℝ).compContinuousLinearMap
    (fun _ => Wiener.X.subtypeL)
  ((n.factorial : ℝ)⁻¹) • Wiener.realProj.compContinuousMultilinearMap G

theorem realKernelForm_apply {n : ℕ} {τ s ω γ : ℝ}
    (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hγ : 0 < γ) (hd : Strip.dioph ω τ γ)
    (f : Fin n → Wiener.X) :
    realKernelForm hτ hs hγ hd f =
      ((n.factorial : ℝ)⁻¹) • Wiener.realProj
        (weightedKernelSum τ s ω (rotationUnit_nonresonant hd hγ) (fun i => (f i).val)) := by
  let h := (Classical.choose_spec (weightedKernelMultilinear_extension (n := n) hτ hs)).2 hγ hd
  let F := Classical.choose h
  change ((n.factorial : ℝ)⁻¹) • Wiener.realProj (F (fun i => (f i).val)) = _
  rw [(Classical.choose_spec h).1]

theorem realKernelForm_bound {τ s : ℝ} {n : ℕ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ω γ : ℝ} (hγ : 0 < γ) (hd : Strip.dioph ω τ γ),
      ‖(realKernelForm hτ hs hγ hd :
        ContinuousMultilinearMap ℝ (fun _ : Fin n => Wiener.X) Wiener.X)‖ ≤ C*(γ⁻¹)^(2*n) := by
  obtain ⟨C,hC,h⟩ := weightedKernelSum_bound (n := n) hτ hs
  let scale := (n.factorial : ℝ)⁻¹
  refine ⟨scale*C,by dsimp [scale]; positivity,?_⟩
  intro ω γ hγ hd
  apply ContinuousMultilinearMap.opNorm_le_bound (by dsimp [scale]; positivity)
  intro f
  rw [realKernelForm_apply,norm_smul]
  have hScale : 0 ≤ scale := by dsimp [scale]; positivity
  change ‖scale‖*‖Wiener.realProj _‖ ≤ _
  rw [Real.norm_of_nonneg hScale]
  have hh := (Wiener.realProj_norm _).trans (h hγ hd (fun i => (f i).val)).2
  have he (i : Fin n) : ‖(f i).val‖ = ‖f i‖ := rfl
  exact (mul_le_mul_of_nonneg_left hh hScale).trans_eq (by simp only [he]; ring)

theorem realKernelForm_cutoff_bounds {ω τ s γ : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hγ : 0 < γ)
    (hd : Strip.dioph ω τ γ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (f : Fin n → Wiener.X),
      let U := realKernelForm (n := n) hτ hs hγ hd
      ‖U f-U (fun i => Wiener.proj N (f i))‖ ≤
        C*Strip.phi ω (2*τ) (N+1)*∏ i, ‖f i‖ ∧
      ‖U f-Wiener.proj N (U f)‖ ≤ C*Strip.phi ω (2*τ) (N+1)*∏ i, ‖f i‖ := by
  obtain ⟨C,hC,h⟩ := weightedKernelSum_cutoff_bounds hτ hs hγ hd n
  let scale := (n.factorial : ℝ)⁻¹
  have hScale : 0 ≤ scale := by dsimp [scale]; positivity
  refine ⟨scale*C,mul_nonneg hScale hC,?_⟩
  intro N f
  let g := fun i => (f i : Wiener.X).val
  let U := weightedKernelSum (n := n) τ s ω (rotationUnit_nonresonant hd hγ)
  change ‖realKernelForm hτ hs hγ hd f - realKernelForm hτ hs hγ hd (fun i => Wiener.proj N (f i))‖ ≤ _ ∧
    ‖realKernelForm hτ hs hγ hd f - Wiener.proj N (realKernelForm hτ hs hγ hd f)‖ ≤ _
  simp only [realKernelForm_apply, map_smul,← Wiener.realProj_clip,← smul_sub,← map_sub,norm_smul]
  change ‖scale‖*‖Wiener.realProj (U g-U (fun i => Wiener.clip N (g i)))‖ ≤ _ ∧
    ‖scale‖*‖Wiener.realProj (U g-Wiener.clip N (U g))‖ ≤ _
  rw [Real.norm_of_nonneg hScale]
  have he (i : Fin n) : ‖g i‖ = ‖f i‖ := rfl
  constructor
  · exact (mul_le_mul_of_nonneg_left ((Wiener.realProj_norm _).trans (h N g).1) hScale).trans_eq (by simp only [he]; ring)
  · exact (mul_le_mul_of_nonneg_left ((Wiener.realProj_norm _).trans (h N g).2) hScale).trans_eq (by simp only [he]; ring)

end KAM.I.Coeff.Laurent
