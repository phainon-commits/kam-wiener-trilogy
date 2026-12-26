import KAM.III.CellActual
import KAM.III.CellJoint
import KAM.III.RotationGlobal
import KAM.III.RotationTail

/-! A common arithmetic input for the positive lags; the zeroth lag is handled separately. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}

open Wiener (X proj)
open Filter
variable {hw : Irrational ω} {d : SparsePairs hw} {K j : ℕ} {a : X} {ξ : Strip.Seq}


def SlowSource (ω p C : ℝ) (u : Strip.Seq) : Prop :=
  ∃ F : X, u = axisPrefix ω F ⌊p^(0.49999:ℝ)⌋₊ ∧ ‖F‖ ≤ Shell.small 2 C r ∧
    ‖F‖ ≤ 1 ∧ 4*rotationGlobalConstant C*‖F‖ ≤ 1 ∧
    logTailConstant slowInverseConstant*‖F‖ ≤ 1/32

def NearLaw (d : SparsePairs hw) (C R Creg : ℝ) : Prop :=
  ∀ᶠ j : ℕ in atTop,
    ∀ {L : ℕ} {l t : ℝ} {u v f g : Strip.Seq},
    Scale (d.P (j+1)) (d.U (j+1)) L l 0 →
    Actual (d.U (j+1)) ω (d.P (j+1)) t C u v f g →
    SlowSource ω (d.P (j+1)) Creg u →
    Signed (d.P (j+1)) (d.U (j+1)) L l C R u v f g

theorem scale_exists (d : SparsePairs hw) (j : ℕ) (hp : Large (d.P j))
    (hp₁ : 1 < (d.P j:ℝ)) (hL : (d.P j:ℝ)^(1.505-b₀) ≤ L)
    (ht : (L:ℝ) ≤ lStar (d.P j)) :
    ∃ l, Scale (d.P j) (d.U j) L l 0 := by
  let p := (d.P j:ℝ)
  let l := Real.log L / Real.log p
  have h₁ := Real.log_pos hp₁
  have hl := (Real.rpow_pos_of_pos hp.pos _).trans_le hL
  have he : (L:ℝ) = p^l := by
    rw [Real.rpow_def_of_pos hp.pos,show Real.log p*l = Real.log L from mul_div_cancel₀ _ h₁.ne',
      Real.exp_log hl]
  have ho {x y : ℝ} (h : p^x ≤ p^y) : x ≤ y :=
    le_of_not_gt fun ht => h.not_gt (Real.rpow_lt_rpow_of_exponent_lt hp₁ ht)
  have h₂ : p^l ≤ p^(alpha+0.0008) := by
    rw [← he,Real.rpow_add hp.pos]
    exact ht
  exact ⟨l,hp,SparsePairs.den_pos hw _,(Under.pair d j).le,root_P d j,he,ho (hL.trans he.le),
    ho h₂,le_rfl,by norm_num⟩

theorem size_below (d : SparsePairs hw) (j : ℕ) (hp : Large (d.P j))
    (hL : (L:ℝ) ≤ lStar (d.P j)) : L ≤ d.Q j := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine hL.trans (le_trans ?_ (d.Q_bounds j).1)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,lStar,kStar]
  exact ((hp.two.mul ((hp.power _).mul (hp.power _))).relax (by norm_num [fee,alpha])).le

end KAM.III.Cells
