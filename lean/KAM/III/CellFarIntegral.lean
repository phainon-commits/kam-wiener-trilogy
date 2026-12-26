import KAM.III.CellFar

/-! Two ranges of the shift give enough saving without a harmonic-sum estimate. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow
variable {p M w l q r z : ℝ} {S R : Finset ℤ} {A H G B : ℝ → ℝ}

variable {ι : Type*} {T : Finset ι} {J : ι → Chunk U}

variable {C δ t : ℝ} {ν : ℕ} {I : Arc U}


theorem far_ratio (hp : Large p) (hq : 0.523 ≤ q) (hq' : 1.718 ≤ q+(1.99+a))
    (ht : p^a ≤ |t|) :
    p^(2.512:ℝ)* |t|+p^(1.717:ℝ) ≤ p^q*(p^(1.99:ℝ)* |t|) := by
  have hl : p^(1.717:ℝ) ≤ p^(q+1.99-0.0005)* |t| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hp.pos.le (q+1.99-0.0005)))
    rw [← Real.rpow_add hp.pos]
    exact hp.raise (by linarith)
  refine (add_le_add le_rfl hl).trans ?_
  rw [← add_mul,← mul_assoc,← Real.rpow_add hp.pos]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine (((hp.power _).plus (hp.power _) hp.two).relax ?_).le
  rw [max_eq_right (by linarith)]
  unfold fee
  linarith

theorem far_integral (s : Scale P U L l w) (h : Signal P H G B) (ha : Weight A M)
    (hm : M ≤ (P:ℝ)^(0.519:ℝ)) (hq : 0.523 ≤ q) (hq' : 1.718 ≤ q+(1.99+a))
    (ht : (P:ℝ)^a ≤ |shift P U ν j|)
    (hf : Far I P G B n (node P j) (shift P U ν j)) :
    ‖I.integral A H P ν j n‖ ≤ (P:ℝ)^(q-0.489-(1.99+a)) := by
  let t := shift P U ν j
  let p := (P:ℝ)
  let δ := node P j
  have hp := s.toLarge
  rcases (I.lo_le_hi t).eq_or_lt with he|he
  · rw [Arc.integral,he,intervalIntegral.integral_same,norm_zero]
    exact Real.rpow_nonneg hp.pos.le _
  have hl := (Arc.mutual he (Set.left_mem_Icc.mpr he.le)).1.1
  have hu := (Arc.mutual he (Set.right_mem_Icc.mpr he.le)).1.2
  have hlen := (sub_le_sub hu hl).trans (I.length s)
  have hM := (hp.power _).lower ha.nonneg hm
  have hz : p^((1.99:ℝ)+a) ≤ p^(1.99:ℝ)* |t| := by
    rw [Real.rpow_add hp.pos]
    exact mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hp.pos.le _)
  unfold Arc.integral Arc.kernel
  simp_rw [← Complex.ofReal_mul]
  exact hp.arc_cost (ha.twice t) he.le ((hp.two.mul hM).relax (by norm_num [fee])).le
    (by linarith) hz hlen (derivative_diff n δ U h.first) (derivative_diff n δ U h.second)
    (continuous_diff n δ U h.regular) (fun x hx => (hf x (Arc.mutual he hx)).1)
    (fun x hx => (hf x (Arc.mutual he hx)).2.trans (far_ratio hp hq hq' ht))

end KAM.III.Cells
