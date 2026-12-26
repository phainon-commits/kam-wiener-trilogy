import KAM.III.CellTranslate
import KAM.III.CellLevel
import KAM.III.CellCurvature

/-! Replacing the local displacement by a translation of whole cells and a smooth residual. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}


theorem abs_compare {v₀ v₁ u₀ u₁ u₂ r s : ℝ}
    (h₀ : |v₀-u₀| ≤ r) (h₁ : |v₁-u₂| ≤ r) (h₂ : |u₂-u₁| ≤ s) :
    |v₁-v₀| ≤ |u₁-u₀| + s+2*r ∧ |u₁-u₀| ≤ |v₁-v₀| + s+2*r := by
  have ht := (abs_abs_sub_abs_le_abs_sub (v₁-v₀) (u₁-u₀))
  have hu : |v₁-v₀-(u₁-u₀)| ≤ s+2*r := by
    rw [show v₁-v₀-(u₁-u₀)=v₁-u₂+(u₂-u₁)-(v₀-u₀) by ring]
    refine (abs_sub ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add h₁ h₂)) h₀).trans ?_)
    linarith
  have hv := abs_le.mp (ht.trans hu)
  constructor <;> linarith only [hv.1,hv.2]

namespace PhysicalData
variable (h : PhysicalData U p C u v f g)
include h

theorem slope_compare (x y : ℝ) (i : ℤ) :
    |velocity u v f g (y+node U i)-velocity u v f g x| ≤
      |principal u v y-principal u v x| + (2*C*p^(0.0484:ℝ)* |node U i|)+2*p^(-0.79:ℝ) ∧
    |principal u v y-principal u v x| ≤
      |velocity u v f g (y+node U i)-velocity u v f g x| + 
        (2*C*p^(0.0484:ℝ)* |node U i|)+2*p^(-0.79:ℝ) :=
  abs_compare (h.slope_error _) (h.slope_error _) (h.principal_translate _ _)

theorem accel_compare (hp : Large p) (hC : Under p C fee) (i : ℤ)
    (hi : |node U i| ≤ p^(-0.3439:ℝ)) (x y : ℝ) :
    |accel u v f g (y+node U i)-accel u v f g x| ≤
      p^(0.996:ℝ)* |y-x| + p^(0.20:ℝ) := by
  have hh := (abs_compare (h.curve_error x) (h.curve_error (y+node U i))
    (h.translated_bound hp hC i hi y)).1
  have hk := secant_bound h.curvature_deriv (h.third_bound hp hC) x y
  have hm := (((hp.power 0.1996).plus (hp.two.mul (hp.power 0.001)) hp.two).relax
    (by norm_num [fee] : fee+max 0.1996 (fee+0.001) ≤ 0.20)).le
  rw [add_assoc] at hh
  exact hh.trans (add_le_add hk hm)

end PhysicalData
end KAM.III.Cells
