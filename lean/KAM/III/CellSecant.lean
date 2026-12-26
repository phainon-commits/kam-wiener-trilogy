import KAM.III.CellModel

/-! Mean-value identities for comparing the two step sizes in a cell. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}


theorem abs_secant {F G : ℝ → ℝ} (h : ∀ x, HasDerivAt F (G x) x)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    ∃ z ∈ Set.Icc a b, |F y-F x| = |G z| * |y-x| := by
  have hs (u v : ℝ) (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (huv : u ≤ v) :
      ∃ z ∈ Set.Icc a b, |F v-F u| = |G z| * |v-u| := by
    rcases huv.eq_or_lt with he|he
    · subst v
      exact ⟨u,hu,by simp⟩
    obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_slope F he
      (fun t _ => (h t).continuousAt.continuousWithinAt)
      (fun t _ => (h t).differentiableAt.differentiableWithinAt)
    rw [(h z).deriv] at hz'
    exact ⟨z,⟨hu.1.trans hz.1.le,hz.2.le.trans hv.2⟩,by
      rw [← (eq_div_iff (sub_pos.mpr he).ne').mp hz',abs_mul]⟩
  rcases le_total x y with h₁|h₁
  · exact hs x y hx hy h₁
  simpa only [abs_sub_comm (F x) (F y),abs_sub_comm x y] using hs y x hy hx h₁

theorem secant_bound {F G : ℝ → ℝ} (h : ∀ x, HasDerivAt F (G x) x)
    (hb : ∀ x, |G x| ≤ a) (x y : ℝ) :
    |F y-F x| ≤ a* |y-x| := by
  obtain ⟨z,_,he⟩ := abs_secant h (Set.left_mem_uIcc (a:=x) (b:=y))
    (Set.right_mem_uIcc (a:=x) (b:=y))
  exact he.le.trans (mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _))

namespace PhysicalData
variable (h : PhysicalData U p C u v f g)
include h

theorem translate (i : ℤ) (x : ℝ) :
    liftJet v 0 (x+node U i) = liftJet v 0 x+node U i := by
  simp only [liftJet,h.fast i x]
  ring

theorem periodic_first (i : ℤ) (x : ℝ) :
    liftJet v 1 (x+node U i) = liftJet v 1 x := by
  have hd := (h.jets.dψ 0 (x+node U i)).comp_add_const x (node U i)
  have he : (fun y => liftJet v 0 (y+node U i)) = fun y => liftJet v 0 y + node U i :=
    funext (h.translate i)
  rw [he] at hd
  exact hd.unique ((h.jets.dψ 0 x).add_const _)

theorem periodic_second (i : ℤ) (x : ℝ) :
    liftJet v 2 (x+node U i) = liftJet v 2 x := by
  have hd := (h.jets.dψ 1 (x+node U i)).comp_add_const x (node U i)
  rw [funext (h.periodic_first i)] at hd
  exact hd.unique (h.jets.dψ 1 x)

end PhysicalData
end KAM.III.Cells
