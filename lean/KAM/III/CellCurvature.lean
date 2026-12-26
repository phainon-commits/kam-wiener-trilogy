import KAM.III.CellPrincipal

/-! The physical third derivative of the pure composition. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}


def third (u v : Strip.Seq) (x : ℝ) :=
  slopeJet u 2 (liftJet v 0 x)*liftJet v 1 x^3+
  3*slopeJet u 1 (liftJet v 0 x)*liftJet v 1 x*liftJet v 2 x+
  slopeJet u 0 (liftJet v 0 x)*liftJet v 3 x

namespace PhysicalData
variable (h : PhysicalData U p C u v f g)
include h

theorem curvature_deriv (x : ℝ) : HasDerivAt (curvature u v) (third u v x) x := by
  have ha := (h.jets.dA 1 _).comp x (h.jets.dψ 0 x)
  have hb := (h.jets.dA 0 _).comp x (h.jets.dψ 0 x)
  have he := (ha.mul ((h.jets.dψ 1 x).pow 2)).add (hb.mul (h.jets.dψ 2 x))
  convert he using 1 <;> try rfl
  unfold third
  simp only [Function.comp_apply]
  norm_num
  ring

theorem third_bound (hp : Large p) (hC : Under p C fee) (x : ℝ) :
    |third u v x| ≤ p^(0.996:ℝ) := by
  let y := liftJet v 0 x
  have h₂ := (hC.mul (hp.power _)).lower (abs_nonneg _) (h.slow_second y)
  have h₁ := (hC.mul (hp.power _)).lower (abs_nonneg _) (h.jets.first y)
  have h₀ := hp.two.lower (abs_nonneg _) (h.slow_speed y)
  have hψ := hp.two.lower (abs_nonneg _) (h.speed x)
  have hV := (hC.mul (hp.power _)).lower (abs_nonneg _) (h.jets.sharp x)
  have hW := (hC.mul (hp.power _)).lower (abs_nonneg _) (h.jets.third x)
  have h₃ := hp.small.lower (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  unfold third
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  have hu := (h₂.mul (hψ.pow 3)).plus (((h₃.mul h₁).mul hψ).mul hV) hp.two
  exact ((hu.plus (h₀.mul hW) hp.two).relax (by norm_num [fee])).le

end PhysicalData
end KAM.III.Cells
