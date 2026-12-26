import KAM.III.CellPhysicalData
import KAM.III.CellSecant

/-! Curvature of the slow lift composed with the fast change of coordinates. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}

variable {M s T : ℝ} {I : Arc U}

namespace PhysicalData
variable (h : PhysicalData U p C u v f g)
include h


theorem speed (x : ℝ) : |liftJet v 1 x| ≤ 2 := by
  rw [abs_of_nonneg ((show (0:ℝ) ≤ 1/2 by norm_num).trans (h.jets.psi x).1)]
  exact (h.jets.psi x).2

theorem slow_speed (x : ℝ) : |slopeJet u 0 x| ≤ 2 := by
  rw [abs_of_nonneg ((show (0:ℝ) ≤ 1/2 by norm_num).trans (h.jets.slope x).1)]
  exact (h.jets.slope x).2

theorem slow_second (x : ℝ) : |slopeJet u 2 x| ≤ C*p^(0.14:ℝ) := by
  simpa using h.jets.rest 0 (by decide) x

theorem lower_component (x : ℝ) :
    (1/2)* |liftJet v 2 x| ≤ |slopeJet u 0 (liftJet v 0 x)*liftJet v 2 x| := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((h.jets.slope _).1.trans (le_abs_self _)) (abs_nonneg _)

theorem upper_component (x : ℝ) :
    |slopeJet u 0 (liftJet v 0 x)*liftJet v 2 x| ≤ 2* |liftJet v 2 x| := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h.slow_speed _) (abs_nonneg _)

theorem tail (x : ℝ) :
    |slopeJet u 1 (liftJet v 0 x)*liftJet v 1 x^2| ≤ C*p^(0.0484:ℝ)*2^2 := by
  rw [abs_mul,abs_pow]
  exact mul_le_mul (h.jets.first _)
    (pow_le_pow_left₀ (abs_nonneg _) (h.speed _) _) (sq_nonneg _)
    ((abs_nonneg _).trans (h.jets.first (liftJet v 0 x)))

theorem curvature_bounds (x : ℝ) :
    (1/2)* |liftJet v 2 x|-C*p^(0.0484:ℝ)*2^2 ≤ |curvature u v x| ∧
    |curvature u v x| ≤ C*p^(0.0484:ℝ)*2^2 + 2* |liftJet v 2 x| := by
  unfold curvature
  constructor
  · have h₁ := h.lower_component x
    have h₂ := h.tail x
    have hx (a b : ℝ) : |b| ≤ |a+b| + |a| := by simpa using (abs_sub (a+b) a)
    linarith only [h₁,h₂,hx (slopeJet u 1 (liftJet v 0 x)*liftJet v 1 x^2)
      (slopeJet u 0 (liftJet v 0 x)*liftJet v 2 x)]
  exact (abs_add_le ..).trans (add_le_add (h.tail x) (h.upper_component x))

end PhysicalData
end KAM.III.Cells
