import KAM.I.ShellCorollary

/-! Assemble homogeneous extensions one degree at a time. No consistency
in the choice of multilinear representatives is needed. -/
noncomputable section
namespace KAM.I.Shell
open Fit Grid Envelope Filter Topology Asymptotics
open Jet (Forms Extends)
open Wiener (X)

def hasRow (ω r s : ℝ) (j : ℕ) : Prop :=
  ∃ M : ContinuousMultilinearMap ℝ (fun _ : Fin j => X) X,
    Extends ω r s j (fun x => M (fun _ => x))

variable {ω r s : ℝ} {n : ℕ} {A : Forms}

theorem rows_exist (he : ∀ j, j ≤ n → hasRow ω r s (j+1)) :
    ∃ A : Forms, (∀ x, diag A x 0 = 0) ∧
      ∀ j, 1 ≤ j → j ≤ n+1 → Extends ω r s j (fun x => diag A x j) := by
  have hh (j : ℕ) : ∃ M : ContinuousMultilinearMap ℝ (fun _ : Fin j => X) X,
      (j = 0 → M = 0) ∧
      (1 ≤ j → j ≤ n+1 → Extends ω r s j (fun x => M (fun _ => x))) := by
    cases j with
    | zero => exact ⟨0,fun _ => rfl,fun h => by omega⟩
    | succ j =>
      by_cases hj : j ≤ n
      · obtain ⟨M,hM⟩ := he j hj
        exact ⟨M,fun h => by omega,fun _ _ => hM⟩
      · exact ⟨0,fun _ => rfl,fun _ h => by omega⟩
  choose A hA hB using hh
  exact ⟨A,fun x => by rw [diag,hA 0 rfl]; rfl,hB⟩

theorem H_le_order {j : ℕ} (hj : j ≤ n)
    (hb : BddAbove (Set.range (H n (Strip.K ω (r-s))))) :
    BddAbove (Set.range (H j (Strip.K ω (r-s)))) := by
  obtain ⟨b,hb⟩ := hb
  exact ⟨b,fun _ ⟨q,hq⟩ => hq ▸ ((Strip.K_weight ω (r-s)).mono hj q).trans
    (hb (Set.mem_range_self q))⟩

theorem Response.next_iff (h : Response ω r s n A)
    (hc : BddAbove (Set.range (H (n+1) (Strip.K ω (r-s)))) ↔ hasRow ω r s (n+2)) :
    remainder ω r s n A =O[𝓝[>] 0] (fun t : ℝ => t^(n+2)) ↔ hasRow ω r s (n+2) :=
  h.next.trans hc

theorem taylor_unique {A B : Forms}
    (ha : ∀ x, diag A x 0 = 0) (hb : ∀ x, diag B x 0 = 0)
    (he : ∀ j, 1 ≤ j → j ≤ n+1 → Extends ω r s j (fun x => diag A x j))
    (hf : ∀ j, 1 ≤ j → j ≤ n+1 → Extends ω r s j (fun x => diag B x j)) :
    taylor (n+1) A = taylor (n+1) B := by
  funext x
  apply Finset.sum_congr rfl
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl|hp
  · rw [ha,hb]
  exact congrFun (Jet.extension_unique (Jet.diag_continuous A j)
    (Jet.diag_continuous B j) (he j hp (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    (hf j hp (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))) x

end KAM.I.Shell
