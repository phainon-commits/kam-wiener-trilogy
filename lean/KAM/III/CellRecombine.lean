import KAM.III.CellMeasure
import KAM.III.CellPhysicalClass

/-! The eight central contributions recover the true coefficient of a layer. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}

variable {M E R K : ℝ} {A : ℝ → ℝ} {I : Arc U} {cls : ℤ → Fin 8} {i₀ : Fin 8}


open KAM.III.Positive

theorem recombine (hp : Large P) (hU : 0 < U)
    (h : Continuous (model u v f g))
    (layer : Bright.Layer P U (level P w) (liftJet v 2) A M K)
    (per : ∀ n : ℤ, Function.Periodic A (node U n))
    (cls : ℤ → Fin 8) (L : ℕ) (m : ℤ) :
    coefficient (model u v f g) A L (row P 0 m) =
    ∑ i : Fin 8, ∑ k ∈ layout P U layer.arcs,
      (plan P id cls i k).valueAt A (column L (model u v f g)) P m := by
  rw [row,zero_add,arc_measures hU h layer per]
  simp only [layout,sum_product,Chunk.valueAt,plan,id_eq]
  rw [sum_comm (s:=univ)]
  exact sum_congr rfl fun I _ => partition hp.one cls
    (fun n => moment (I.trace A (column L (model u v f g)) n) ((P:ℤ)*m))

theorem high_rows (s : Scale P U L l w)
    (h : PhysicalData U P C u v f g) (hC : Under P C fee)
    (layer : Bright.Layer P U (level P w) (liftJet v 2) A M K)
    (hK : Under P K fee) (cls : ℤ → Fin 8)
    (per : ∀ n : ℤ, Function.Periodic A (node U n))
    (hR : 1 ≤ R) (hc : 32*C ≤ R) (he : Under P E 0.000005)
    {F : Finset ℤ} (hF : ∀ m ∈ F, |(P:ℝ)*m-L| ≤ (L:ℝ)/4)
    (hb : ∀ i : Fin 8, part (layout P U layer.arcs) (plan P id cls i) A
      (column L (model u v f g)) P (slowLag P l i) R w ≤ E*(P:ℝ)^(-w-0.00008)) :
    (∑ m ∈ F, ‖coefficient (model u v f g) A L (row P 0 m)‖) ≤
      (P:ℝ)^(max 0 (l-alpha)-0.000028) := by
  have hp := s.toLarge
  have hh : Continuous (model u v f g) := continuous_iff_continuousAt.mpr fun x => (h.first x).continuousAt
  simp_rw [recombine hp s.mesh hh layer per cls L]
  refine (sum_le_sum (fun m _ => norm_sum_le ..)).trans ?_
  rw [sum_comm]
  have h₈ := hp.small.lower (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have hT : ((univ : Finset (Fin 8)).card:ℝ) ≤ (P:ℝ)^fee := by simpa using h₈.le
  exact (hp.sum hT (fun i _ => physical_class s h hC layer hK cls i hR hc he hF (hb i))).trans
    (hp.raise (by unfold fee; linarith))

end KAM.III.Cells
