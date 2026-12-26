import KAM.I.FormalCoeffPhysical
import KAM.I.JetMarked
import KAM.I.JetConsequences

/-! Paper I, coefficient theorem. For an order n+1 diagonal the
critical input index is 2τ+n+s. All extensions agree with the
unprojected finite Fourier recursion on every trigonometric input. -/
noncomputable section
namespace KAM.I.Jet
open Strip Coeff.Laurent Filter Topology
open Wiener (X)

variable {ω r s τ γ : ℝ} {n : ℕ}

theorem diagonal_extends (n : ℕ) (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (hγ : 0 < γ) (hd : dioph ω τ γ) :
    Extends ω (2*τ+n+s) s (n+1) (kernelDiagonal n hτ hs hγ hd) := by
  have he : Coeff.labelExponent τ (n+1) = 2*τ+n := by
    rw [Coeff.labelExponent,Nat.cast_add,Nat.cast_one]
    ring
  rw [← he]
  exact realKernelForm_extends hτ hs hγ hd

theorem uniform_rows (n : ℕ) (hτ : 0 ≤ τ) (hs : 0 ≤ s) : UniformRows τ s n := by
  obtain ⟨C,hC,h⟩ := kernel_uniform n hτ hs
  refine ⟨C,hC,fun ω hw hg => ?_⟩
  have hd := dioph_gamma ω τ
  exact ⟨_,kernel_result hw hτ hs hg hd rfl (diagonal_extends n hτ hs hg hd),h hg hd⟩

theorem coefficient (hw : Irrational ω) (hs : 0 ≤ s) (hb : Criterion ω r s n) :
    ∃ Q : X → X, RowResult ω r s n Q :=
  hb.row hw (fun _ h => uniform_rows n (zero_le_one.trans h) hs)

theorem coefficient_iff (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s) (n : ℕ) :
    BoundedCoefficient ω r s (n+1) ↔ Criterion ω r s n := by
  refine ⟨fun h => h.necessary hw hr hs,fun hb => ?_⟩
  obtain ⟨_,h⟩ := coefficient hw hs hb
  exact h.coefficient

theorem bounded_values_iff (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s) (n : ℕ) :
    (∃ F : X → X, Extends ω r s (n+1) F ∧ ∃ B : ℝ, ∀ x, ‖x‖ ≤ 1 → ‖F x‖ ≤ B) ↔
      Criterion ω r s n := by
  refine ⟨Criterion.of_bounded_values hw hr hs,fun hb => ?_⟩
  obtain ⟨Q,h⟩ := coefficient hw hs hb
  exact ⟨Q,h.2.1,h.1.bounded⟩

theorem coefficient_sharp (n : ℕ) (hτ : 1 ≤ τ) (hs : 0 ≤ s) :
    SharpRows τ s n :=
  (uniform_rows n (zero_le_one.trans hτ) hs).sharp hτ hs

theorem no_smaller_power (n : ℕ) (hτ : 1 ≤ τ) (hs : 0 ≤ s) {p : ℝ}
    (hp : p < ↑(2*(n+1):ℕ)) (B : ℝ) :
    ∀ᶠ m : ℕ in atTop, Irrational (nearZero m) ∧ 0 < gamma (nearZero m) τ ∧
      ∃ Q, RowResult (nearZero m) (2*τ+n+s) s n Q ∧
        B*((gamma (nearZero m) τ)⁻¹)^p < polyNorm Q :=
  (coefficient_sharp n hτ hs).obstruction hp B

end KAM.I.Jet
