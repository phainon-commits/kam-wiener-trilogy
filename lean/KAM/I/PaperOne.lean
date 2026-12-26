import KAM.I.CoefficientTheorem
import KAM.I.ShellPeano

/-! Paper I. The Taylor polynomials on the full input space are
constructed from the arithmetic criterion alone. The extra existence
hypothesis occurs only in degree one. -/
noncomputable section
namespace KAM.I.Shell
open Grid Envelope Filter Topology Asymptotics
open Jet (Forms Extends Criterion BoundedCoefficient)

variable {ω r s : ℝ} {n : ℕ}

theorem arithmetic_row (hw : Irrational ω) (hs : 0 ≤ s)
    (j : ℕ) (hb : BddAbove (Set.range (H j (Strip.K ω (r-s))))) :
    hasRow ω r s (j+1) := by
  obtain ⟨Q,h⟩ := Jet.coefficient hw hs hb
  obtain ⟨B,_,he⟩ := h.1
  exact ⟨B,by rw [← funext he]; exact h.2.1⟩

theorem thm_radius (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hb : Criterion ω r s n)
    (hex : n = 0 → ∃ α g, 0 < g ∧ Strip.dioph ω α g ∧ 2*α+1 ≤ r) :
    ∃ A : Forms, (∀ j, Symmetric (A j)) ∧ (∀ x, diag A x 0 = 0) ∧
      (∀ j, 1 ≤ j → j ≤ n+1 → Extends ω r s j (fun x => diag A x j)) ∧
      Response ω r s n A ∧
      (remainder ω r s n A =O[𝓝[>] 0] (fun t : ℝ => t^(n+2)) ↔
        BoundedCoefficient ω r s (n+2)) := by
  obtain ⟨B,hz,hB⟩ := rows_exist (n := n)
    (fun j hj => arithmetic_row hw hs j (H_le_order hj hb))
  let A : Forms := fun j => sym (B j)
  have hdiag (x j) : diag A x j = diag B x j := sym_diagonal (B j) x
  have h₀ (x) : diag A x 0 = 0 := (hdiag x 0).trans (hz x)
  have he (j) (hj : 1 ≤ j) (hu : j ≤ n+1) :
      Extends ω r s j (fun x => diag A x j) := by
    simpa only [hdiag] using (show Extends ω r s j (fun x => diag B x j) from hB j hj hu)
  have hR := actual_radius hw hr hs hex h₀ he
  exact ⟨A,fun _ => symmetric_sym _,h₀,he,hR,
    hR.next.trans (Jet.coefficient_iff hw hr hs (n+1)).symm⟩

theorem thm_peano (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hex : n = 0 → ∃ α g, 0 < g ∧ Strip.dioph ω α g ∧ 2*α+1 ≤ r) :
    HasExpansion ω r s (n+1) ↔ Tendsto (H n (Strip.K ω (r-s))) atTop (𝓝 0) := by
  refine ⟨fun h => h.necessary hw hr hs hex,fun h => ?_⟩
  obtain ⟨_,_,_,_,hR,_⟩ := thm_radius hw hr hs h.bddAbove_range hex
  exact hR.expansion hw hs hex h

theorem thm_peano_higher (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hn : 1 ≤ n) :
    HasExpansion ω r s (n+1) ↔ Tendsto (H n (Strip.K ω (r-s))) atTop (𝓝 0) :=
  thm_peano hw hr hs (fun _ => by omega)

end KAM.I.Shell
