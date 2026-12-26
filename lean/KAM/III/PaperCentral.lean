import KAM.III.CellConclusion
import KAM.III.RationalNearLaw
import KAM.III.PairMain

/-! Analytic central estimate and all-cutoff theorem for actual sparse pairs. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.II

variable {ω : ℝ} {hw : Irrational ω}

/-- Quarter-band bound, with uniformity over the full ball of admissible forces. -/
theorem lem_paper_central (h : SparsePairs hw) : CentralLaw h :=
  Cells.central_of_near h (fun reg hR => rational_near_law h reg Flow.endpointCost_ge hR)

/-- All-cutoff recovery for the prescribed rotation, including the single-pair lower class. -/
theorem th_paper_main (h : SparsePairs hw) :
    (∀ N : ℕ, rho ω r N ≤ 2^r*envelope hw ((N:ℝ)+1) 0 ∧
      envelope hw ((N:ℝ)+1) 0 ≤ CF.tailCost r*rho ω r N) ∧
    (∃ η A : ℝ, 0 < η ∧ 0 < A ∧ ∀ N : ℕ, ∀ t : ℝ, 0 < t → t ≤ η →
      t*envelope hw ((N:ℝ)+1) t ≤ A*actualJ ω r 0 N (Sparse 1) t ∧
      actualJ ω r 0 N (Sparse 1) t ≤ actualJ ω r 0 N (fun _ => True) t ∧
      actualJ ω r 0 N (fun _ => True) t ≤ actualB ω r 0 N (fun _ => True) t ∧
      actualB ω r 0 N (fun _ => True) t ≤ A*(t*envelope hw ((N:ℝ)+1) t)) :=
  th_paper_main_of_central h (lem_paper_central h).thin

end KAM.III
