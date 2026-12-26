import KAM.I.WienerReal
import KAM.II.ActualRecovery

/-! Allow reconstruction into the full complex Wiener space in weighted coordinates. -/
noncomputable section
namespace KAM.II
open KAM.I
open Wiener (X proj realProj realProj_norm realProj_embed)

/-- Contracting an arbitrary complex reconstruction back to the real mean-zero
space preserves every achievable uniform error bound. This needs no minimizer
and no boundedness assumption on the reconstruction. -/
theorem budgets_eq_complex (u π : X → X) (ok : X → Prop) (t : ℝ) :
    Recovery.budgets u π ok t =
      Recovery.budgets (fun f => (u f).val) π ok t := by
  apply Set.ext
  intro e
  constructor
  · rintro ⟨A,h⟩
    exact ⟨fun x => (A x).val,fun f hf => h f hf⟩
  · rintro ⟨A,h⟩
    refine ⟨fun x => realProj (A x),?_⟩
    intro f hf
    have hp := (realProj_norm ((u f).val - A (π f))).trans (h f hf)
    rw [map_sub,realProj_embed] at hp
    exact hp

/-- The real and full complex output conventions have identical minimax error. -/
theorem actualJ_eq_complex (ω r s : ℝ) (N : ℕ) (ok : X → Prop) (t : ℝ) :
    actualJ ω r s N ok t =
      Recovery.J (fun f => (Shell.actual ω r s f).val) (proj N) ok t :=
  congrArg (fun E : Set ℝ => sInf E)
    (budgets_eq_complex (Shell.actual ω r s) (proj N) ok t)

end KAM.II
