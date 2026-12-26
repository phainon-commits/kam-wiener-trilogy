import KAM.III.CellAdmissible
import KAM.III.CellResidual

/-! Reduction of a real masked class to its positive near shifts. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}

variable {M E R K : ℝ} {A : ℝ → ℝ} {I : Arc U} {cls : ℤ → Fin 8} {i₀ : Fin 8}


theorem physical_class (s : Scale P U L l w)
    (h : PhysicalData U P C u v f g) (hC : Under P C fee)
    (layer : Bright.Layer P U (level P w) (liftJet v 2) A M K)
    (hK : Under P K fee) (cls : ℤ → Fin 8) (i₀ : Fin 8)
    (hR : 1 ≤ R) (hc : 32*C ≤ R) (he : Under P E 0.000005)
    {F : Finset ℤ} (hF : ∀ m ∈ F, |(P:ℝ)*m-L| ≤ (L:ℝ)/4)
    (hb : part (layout P U layer.arcs) (plan P id cls i₀) A
      (column L (model u v f g)) P (slowLag P l i₀) R w ≤ E*(P:ℝ)^(-w-0.00008)) :
    classMass (layout P U layer.arcs) (plan P id cls i₀) A (column L (model u v f g)) P F ≤
      (P:ℝ)^(max 0 (l-alpha) - 0.000029) := by
  have hp := s.toLarge
  have hs := h.signal hp hC (s.size.le.trans (hp.raise s.coarse.2))
  have hv := physical_valid s h hC layer hK cls i₀
  have hf := physical_away s h hC layer cls i₀ hR hc
  have hm := layer.derivative_scale
  have hd := (slow_lag_size s i₀).1
  have hd₀ : 0 < slowLag P l i₀ :=
    Nat.cast_pos (α:=ℝ) |>.mp ((Real.rpow_pos_of_pos hp.pos _).trans_le hd)
  exact class_estimate s hv hd₀ hs layer.regular (hm.trans (hp.raise (by norm_num)))
    (central_rows_card s hF) (average_budget s hv hs layer.regular hm hR hf hd he hb)

end KAM.III.Cells
