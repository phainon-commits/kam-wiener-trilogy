import KAM.III.CellSpeed

/-! The curvature layer parameter and uniform growth on a retained arc. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}


def level (p w : ℝ) := p^(0.5-rationalA+w)

def Strong (I : Arc U) (p w : ℝ) (v : Strip.Seq) :=
  ∀ x ∈ Set.Icc I.left I.right,
    level p w ≤ |liftJet v 2 x| ∧ |liftJet v 2 x| ≤ 10*level p w

theorem level_floor (hp : Large p) (hw : 0 ≤ w) : p^(0.4854:ℝ) ≤ level p w :=
  hp.raise (by linarith [rationalA_range.2])

theorem level_pos (hp : Large p) (w : ℝ) : 0 < level p w :=
  Real.rpow_pos_of_pos hp.pos _

variable {I : Arc U}

theorem PhysicalData.on_arc (h : PhysicalData U p C u v f g)
    (hp : Large p) (hC : Under p C fee) (hw : 0 ≤ w) (hI : Strong I p w v)
    (hx : x ∈ Set.Icc I.left I.right) (n : ℤ) :
    level p w/4 ≤ |curvature u v (x+node U n)| ∧
      |curvature u v (x+node U n)| ≤ 21*level p w := by
  have ht : 4*(C*p^(0.0484:ℝ)*2^2) ≤ level p w := by
    have h₄ := hp.small.lower (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
    exact ((h₄.mul (small_tail hp hC)).relax (by norm_num [fee])).le.trans (level_floor hp hw)
  have hm := h.curvature_bounds (x+node U n)
  rw [h.periodic_second] at hm
  have hv := hI x hx
  constructor <;> linarith [hm.1,hm.2,hv.1,hv.2,level_pos hp w]

theorem PhysicalData.arc_compare (h : PhysicalData U p C u v f g)
    (hp : Large p) (hC : Under p C fee) (hw : 0 ≤ w) (hI : Strong I p w v)
    (hx : x ∈ Set.Icc I.left I.right) (hy : y ∈ Set.Icc I.left I.right) (n : ℤ) :
    level p w/4* |y-x| ≤ |principal u v (y+node U n)-principal u v (x+node U n)| ∧
      |principal u v (y+node U n)-principal u v (x+node U n)| ≤ 21*level p w* |y-x| := by
  have hd (x : ℝ) : HasDerivAt (fun z => principal u v (z+node U n))
      (curvature u v (x+node U n)) x := (principal_deriv h.jets _).comp_add_const x (node U n)
  obtain ⟨z,hz,he⟩ := abs_secant hd hx hy
  have hk := h.on_arc hp hC hw hI hz n
  exact ⟨(mul_le_mul_of_nonneg_right hk.1 (abs_nonneg _)).trans_eq he.symm,
    he.le.trans (mul_le_mul_of_nonneg_right hk.2 (abs_nonneg _))⟩

end KAM.III.Cells
