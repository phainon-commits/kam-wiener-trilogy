import KAM.III.CellPrincipal

/-! Global phase bounds for the low cutoff and for discarding rows. -/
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


omit h in
theorem small_tail (hp : Large p) (hC : Under p C fee) :
    Under p (C*p^(0.0484:ℝ)*2^2) 0.0485 := by
  exact (((hC.mul (hp.power _)).mul (hp.two.pow _)).relax (by norm_num [fee]))

theorem accel_le (hp : Large p) (hC : Under p C fee) (x : ℝ) :
    |accel u v f g x| ≤ 2* |liftJet v 2 x| + p^(0.05:ℝ) := by
  have ht := ((small_tail hp hC).plus (hp.power 0.001) hp.two).relax
    (by norm_num [fee] : fee+max 0.0485 0.001 ≤ (0.05:ℝ))
  have h₁ := (abs_sub (accel u v f g x-curvature u v x) (-curvature u v x))
  rw [sub_neg_eq_add,sub_add_cancel,abs_neg] at h₁
  linarith only [ht.le,h₁,(h.curvature_bounds x).2,h.curve_error x]

theorem accel_upper (hp : Large p) (hC : Under p C fee) (x : ℝ) :
    Under p |accel u v f g x| 0.4951 := by
  have hb := (hC.mul (hp.power _)).lower (abs_nonneg _) (h.jets.sharp x)
  exact (((hp.two.mul hb).plus (hp.power 0.05) hp.two).relax
    (by norm_num [fee])).lower (abs_nonneg _) (h.accel_le hp hC x)

theorem fast_upper (hp : Large p) (hC : Under p C fee) (x : ℝ) :
    |liftJet v 3 x| ≤ p^(0.996:ℝ) :=
  (h.jets.third x).trans ((hC.mul (hp.power _)).relax (by norm_num [fee])).le

theorem signal (hp : Large p) (hC : Under p C fee)
    (hL : (L:ℝ) ≤ p^(1.5154:ℝ)) :
    Signal p (column L (model u v f g)) (column L (velocity u v f g))
      (column L (accel u v f g)) := by
  refine ⟨fun x => (h.first x).const_mul _,fun x => (h.second x).const_mul _,
    continuous_const.mul h.regular,?_⟩
  intro x
  rw [column,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have h₁ := (hp.power _).lower (Nat.cast_nonneg _) hL
  exact ((h₁.mul (h.accel_upper hp hC x)).relax (by norm_num)).le

end PhysicalData
end KAM.III.Cells
