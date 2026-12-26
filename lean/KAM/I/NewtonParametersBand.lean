import KAM.I.NewtonHolStep
import KAM.I.WienerProject
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness

/-! Pointwise finite support gives a common band on a connected line disk. -/
open Filter Topology Metric
noncomputable section
namespace KAM.I.Newton.Parameters
open Strip
variable {F : ℂ → Strip.Seq} {x : ℂ} {r : ℝ}

def FiniteBand (a : Strip.Seq) : Prop := ∃ N : ℕ, ∀ i : ℤ, N < i.natAbs → a i = 0

theorem common_band (hr : 0 < r) (hf : Hol (ball x r) F)
    (hF : ∀ z ∈ ball x r, FiniteBand (F z)) :
    ∃ N : ℕ, ∀ z ∈ ball x r, ∀ i : ℤ, N < i.natAbs → F z i = 0 := by
  let T (N : ℕ) := {z : ℂ | z ∈ ball x r → ∀ i : ℤ, N < i.natAbs → F z i = 0}
  have hc (N) : IsClosed (T N) := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro z hz
    have hh : ¬ (z ∈ ball x r → ∀ i : ℤ, N < i.natAbs → F z i = 0) := hz
    push Not at hh
    obtain ⟨hz',i,hi,he⟩ := hh
    have ht := (hf i).continuousOn.continuousAt (isOpen_ball.mem_nhds hz')
    filter_upwards [isOpen_ball.mem_nhds hz',ht.eventually_ne he] with w hw hw'
    exact fun hw'' => hw' (hw'' hw i hi)
  have he : ⋃ N, T N = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ ball x r
    · obtain ⟨N,hN⟩ := hF z hz
      exact Set.mem_iUnion.mpr ⟨N,fun _ => hN⟩
    · exact Set.mem_iUnion.mpr ⟨0,fun h => False.elim (hz h)⟩
  obtain ⟨z,hz',hz⟩ := (dense_iUnion_interior_of_closed hc he).exists_mem_open
    (isOpen_ball (x := x)) (nonempty_ball.mpr hr)
  obtain ⟨N,hN⟩ := Set.mem_iUnion.mp hz'
  refine ⟨N,?_⟩
  intro w hw i hi
  have hzero : (fun z => F z i) =ᶠ[𝓝 z] (fun _ => (0:ℂ)) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hN,isOpen_ball.mem_nhds hz] with y hy hy'
    exact hy hy' i hi
  exact ((hf i).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (convex_ball x r).isPreconnected hz hzero hw

end KAM.I.Newton.Parameters
