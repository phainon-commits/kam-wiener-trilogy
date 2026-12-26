import KAM.III.CellSpan
import KAM.III.CellGap

/-! The actual phase satisfies both quantitative separation estimates. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}

variable {ν : ℕ} {I : Arc U} {R : ℝ}


theorem scaled_difference (L : ℕ) (H : ℝ → ℝ) (n : ℤ) (P U ν : ℕ) (j : ℤ) (x : ℝ) :
    |Arc.diff (U:=U) (column L H) n (node P j) x| =
      (L:ℝ)* |H (x+shift P U ν j+node U n+node U ν)-H (x+node U n)| := by
  rw [Arc.diff,column,column,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    show x+shift P U ν j+node U n+node U ν = x+node U n+node P j by unfold shift; ring]

theorem PhysicalData.far (s : Scale P U L l w)
    (h : PhysicalData U P C u v f g) (hC : Under P C fee)
    (hR : 1 ≤ R) (hc : 32*C ≤ R) (hI : Strong I P w v) (hd : (D:ℝ) ≤ (P:ℝ)^(0.156:ℝ))
    (hν : ν ∈ range D) (hj : j ∈ indices P) (hn : j ∉ nearby P U ν R w) (n : ℤ) :
    Far I P (column L (velocity u v f g)) (column L (accel u v f g)) n
      (node P j) (shift P U ν j) := by
  intro x hx
  let t := shift P U ν j
  let a := x+node U n
  let b := x+t+node U n
  have hp := s.toLarge
  constructor
  · have hh := (h.arc_compare hp hC s.start hI hx.1 hx.2 n).1
    rw [add_sub_cancel_left] at hh
    have he := (h.slope_compare a b ν).2
    have ht := far_gap hp s.start hR hc hj hn
    have h₁ : level P w/8* |t| ≤ |velocity u v f g (b+node U ν)-velocity u v f g a| := by
      change level P w/4* |t| ≤ |principal u v b-principal u v a| at hh
      change _ ≤ level P w/8* |t| at ht
      linarith only [hh,he,ht]
    rw [scaled_difference L _ _ _ _ ν]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg L))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [level_pay s]) (abs_nonneg _)
  · have ht := h.accel_compare hp hC ν (lag_distance s hd hν) a b
    rw [show b-a=t by unfold a b; ring] at ht
    rw [scaled_difference L _ _ _ _ ν]
    refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg L)).trans ?_
    rw [mul_add,← mul_assoc]
    have hL := ((hp.power _).lower (Nat.cast_nonneg L) s.size.le).relax s.coarse.2
    exact add_le_add (mul_le_mul_of_nonneg_right
      ((hL.mul (hp.power _)).relax (by norm_num)).le (abs_nonneg _))
      ((hL.mul (hp.power _)).relax (by norm_num)).le

end KAM.III.Cells
