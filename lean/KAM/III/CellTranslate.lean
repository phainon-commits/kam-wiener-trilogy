import KAM.III.CellPrincipal

/-! Cell translations act exactly on the slow coordinate and leave the fast derivatives unchanged. -/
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


theorem principal_translate (i : ℤ) (x : ℝ) :
    |principal u v (x+node U i)-principal u v x| ≤
    2*C*p^(0.0484:ℝ)* |node U i| := by
  have he := secant_bound (h.jets.dA 0) h.jets.first (liftJet v 0 x) (liftJet v 0 x+node U i)
  rw [add_sub_cancel_left] at he
  rw [principal,principal,h.translate,h.periodic_first,← sub_mul,abs_mul]
  refine (mul_le_mul he (h.speed _) (abs_nonneg _) ((abs_nonneg _).trans he)).trans_eq ?_
  ring

theorem curvature_translate (i : ℤ) (x : ℝ) :
    |curvature u v (x+node U i)-curvature u v x| ≤
    (C*p^(0.14:ℝ)*2^2+C*p^(0.0484:ℝ)*(C*p^(0.495:ℝ)))* |node U i| := by
  let y := liftJet v 0 x
  have he := secant_bound (h.jets.dA 0) h.jets.first y (y+node U i)
  have ht := secant_bound (h.jets.dA 1) h.slow_second y (y+node U i)
  rw [add_sub_cancel_left] at he ht
  rw [curvature,curvature,h.translate,h.periodic_first,h.periodic_second,add_sub_add_comm,
    ← sub_mul,← sub_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_pow]
  refine (add_le_add (mul_le_mul ht (pow_le_pow_left₀ (abs_nonneg _) (h.speed x) 2)
    (by positivity) ((abs_nonneg _).trans ht))
    (mul_le_mul he (h.jets.sharp x) (abs_nonneg _) ((abs_nonneg _).trans he))).trans_eq ?_
  ring

theorem translated_bound (hp : Large p) (hC : Under p C fee)
    (i : ℤ) (hi : |node U i| ≤ p^(-0.3439:ℝ)) (x : ℝ) :
    |curvature u v (x+node U i)-curvature u v x| ≤ p^(0.1996:ℝ) := by
  have h₁ := (hC.mul (hp.power 0.14)).mul (hp.two.pow 2)
  have h₂ := (hC.mul (hp.power 0.0484)).mul (hC.mul (hp.power 0.495))
  have ht := (hp.power _).lower (abs_nonneg _) hi
  exact (h.curvature_translate i x).trans
    (((h₁.plus h₂ hp.two).mul ht).relax (by norm_num [fee])).le

end PhysicalData
end KAM.III.Cells
