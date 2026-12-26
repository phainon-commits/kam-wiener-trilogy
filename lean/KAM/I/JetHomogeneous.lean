import KAM.I.JetHomRec
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Continuous multilinear representatives on every finite cutoff.
The output projection is only applied on finite-dimensional spans. -/
noncomputable section
namespace KAM.I.Jet
open Strip
open Wiener (X proj indices)

theorem HomModes.realize {j : ℕ} {F : X → Seq} (h : HomModes j F)
    (T : Seq →ₗ[ℝ] X) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin j => X) X,
      ∀ x, A (fun _ => x) = T (F x) := by
  induction h with
  | zero => exact ⟨0,fun x => by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨A,hA⟩ := h₁
    obtain ⟨B,hB⟩ := h₂
    exact ⟨A+B,fun x => by change A _ + B _ = _; rw [hA,hB,map_add]⟩
  | @term a f _ =>
    let B : ℂ →L[ℝ] X :=
      LinearMap.toContinuousLinearMap (T.comp ((LinearMap.toSpanSingleton ℂ Seq f).restrictScalars ℝ))
    let M := ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin j) ℂ
    refine ⟨B.compContinuousMultilinearMap (M.compContinuousLinearMap a),fun x => ?_⟩
    change B (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin j) ℂ (fun i => a i x)) = _
    rw [ContinuousMultilinearMap.mkPiAlgebra_apply]
    rfl

theorem finite_homogeneous (ω r s : ℝ) (hs : 0 ≤ s) (N j : ℕ) (_hj : 0 < j) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin j => X) X,
      ∀ x : X, unpack s (A (fun _ => x)) =
        formal ω (indices N) (unpack r (proj N x)) j j := by
  obtain ⟨T,hT⟩ := (unpack s).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (unpack_inj s))
  obtain ⟨A,hA⟩ := (HomModes.recurrence ω r N j j j).realize T
  refine ⟨A,fun x => ?_⟩
  have he (y : X) : T (unpack s y) = y := DFunLike.congr_fun hT y
  obtain ⟨p,hp⟩ := formal_pack ω r s hs (proj N x) N j
  rw [hA,formal]
  unfold formal at hp
  rw [← hp j,he]

end KAM.I.Jet
