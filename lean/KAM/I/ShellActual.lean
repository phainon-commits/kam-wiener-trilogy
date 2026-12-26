import KAM.I.ShellJets
import KAM.I.JetLower

/-! The response theorem for every bounded extension, with no test,
radius, derivative or strip estimate assumed. -/
noncomputable section
namespace KAM.I.Shell
open Fit Grid Envelope Filter Topology Asymptotics
open Jet (Forms Extends)
open Wiener (X)

variable {ω r s : ℝ} {n : ℕ} {A : Forms}

theorem hasRow.bdd (h : hasRow ω r s (n+1))
    (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    BddAbove (Set.range (H n (Strip.K ω (r-s)))) := by
  obtain ⟨M,hM⟩ := h
  apply hM.bounded_kernel hw hr hs (D := ‖M‖)
  intro x hx
  refine (M.le_opNorm _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right M.opNorm_nonneg (pow_le_one₀ (norm_nonneg _) hx)

theorem actual_radius (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hex : n = 0 → ∃ α g, 0 < g ∧ Strip.dioph ω α g ∧ 2*α+1 ≤ r)
    (hz : ∀ x, diag A x 0 = 0)
    (he : ∀ j, 1 ≤ j → j ≤ n+1 → Extends ω r s j (fun x => diag A x j)) :
    Response ω r s n A := by
  have ht := he (n+1) (Nat.succ_pos _) le_rfl
  have hp : hasRow ω r s (n+1) := ⟨A (n+1),ht⟩
  exact response_of_lower hw hs (hp.bdd hw hr hs) hex hz he
    (coefficient_lower hw hr hs ht)

/-- The only extra input here is the positive direction of the
coefficient theorem for the indicated rotation and two weights. -/
theorem actual_of_rows (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hb : BddAbove (Set.range (H n (Strip.K ω (r-s)))))
    (hex : n = 0 → ∃ α g, 0 < g ∧ Strip.dioph ω α g ∧ 2*α+1 ≤ r)
    (ext : ∀ j, BddAbove (Set.range (H j (Strip.K ω (r-s)))) → hasRow ω r s (j+1)) :
    ∃ A : Forms, (∀ x, diag A x 0 = 0) ∧
      (∀ j, 1 ≤ j → j ≤ n+1 → Extends ω r s j (fun x => diag A x j)) ∧
      Response ω r s n A ∧
      (remainder ω r s n A =O[𝓝[>] 0] (fun t : ℝ => t^(n+2)) ↔ hasRow ω r s (n+2)) := by
  obtain ⟨A,hz,he⟩ := rows_exist (n := n) (fun j hj => ext j (H_le_order hj hb))
  have h := actual_radius hw hr hs hex hz he
  exact ⟨A,hz,he,h,h.next_iff ⟨ext _,fun g => g.bdd hw hr hs⟩⟩

end KAM.I.Shell
