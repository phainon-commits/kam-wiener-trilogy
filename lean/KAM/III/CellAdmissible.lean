import KAM.III.CellAway
import KAM.III.CellPartition
import KAM.III.CellLagSize
import KAM.III.BrightLayer

/-! Admissibility and separation for every real high-curvature piece. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}

variable {M E R K : ℝ} {A : ℝ → ℝ} {I : Arc U} {cls : ℤ → Fin 8} {i₀ : Fin 8}


theorem strong_of_layer (hp : Large p)
    (layer : Bright.Layer p U (level p w) (liftJet v 2) A M K)
    (hi : I ∈ layer.arcs) :
    Strong I p w v := by
  intro x hx
  have hh : 0 ≤ Bright.arcHalo p U :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hp.pos.le _)) (step_nn _)
  exact layer.collar_abs (level_pos hp w).le hi
    ⟨(sub_le_self _ hh).trans hx.1,hx.2.trans (le_add_of_nonneg_right hh)⟩

theorem physical_valid (s : Scale P U L l w)
    (h : PhysicalData U P C u v f g) (hC : Under P C fee)
    (layer : Bright.Layer P U (level P w) (liftJet v 2) A M K)
    (hK : Under P K fee) (cls : ℤ → Fin 8) (i₀ : Fin 8) :
    Valid (layout P U layer.arcs) (plan P id cls i₀) P l w
      (column L (velocity u v f g)) (slowLag P l i₀) := by
  apply layout_valid s (slow_lag_size s i₀).2.1
  · exact layer.count.trans ((hK.mul (s.toLarge.power _)).relax (by norm_num [fee])).le
  intro a ha b _
  exact h.span s hC (strong_of_layer s.toLarge layer ha) (layer.length _ ha) (filter_subset ..)

theorem physical_away (s : Scale P U L l w)
    (h : PhysicalData U P C u v f g) (hC : Under P C fee)
    (layer : Bright.Layer P U (level P w) (liftJet v 2) A M K)
    (cls : ℤ → Fin 8) (i₀ : Fin 8) (hR : 1 ≤ R) (hc : 32*C ≤ R) :
    ∀ i ∈ layout P U layer.arcs, Away (plan P id cls i₀ i) P (slowLag P l i₀)
      (column L (velocity u v f g)) (column L (accel u v f g)) R w := by
  intro i hi ν hν j hj hn n _
  exact h.far s hC hR hc (strong_of_layer s.toLarge layer (mem_product.mp hi).1)
    (slow_lag_size s i₀).2.2 hν hj hn n

end KAM.III.Cells
