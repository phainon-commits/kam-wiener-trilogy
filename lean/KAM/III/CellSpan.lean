import KAM.III.CellNodes

/-! Diameter in a block after the genuine phase is reinserted. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}


theorem span_budget (s : Scale P U L l w) (hC : Under P C fee)
    (hx : x ≤ (P:ℝ)^(-0.501929:ℝ)) (hx' : 0 ≤ x)
    (hy : y ≤ (P:ℝ)^(-0.06999:ℝ)) (hy' : 0 ≤ y) :
    (L:ℝ)*(21*level P w*x+(2*C*(P:ℝ)^(0.0484:ℝ)*y)+2*(P:ℝ)^(-0.79:ℝ)) ≤
      (P:ℝ)^(rowExp l w+1-0.000001) := by
  have hp := s.toLarge
  have hu := hp.small.lower (by norm_num : (0:ℝ) ≤ 21) (by norm_num)
  have ht := hp.power (0.5-rationalA+w)
  have h₁ := (hu.mul ht).mul ((hp.power _).lower hx' hx)
  have h₂ := ((hp.two.mul hC).mul (hp.power 0.0484)).mul ((hp.power _).lower hy' hy)
  have h₃ := hp.two.mul (hp.power (-0.79))
  rw [s.size]
  refine (((hp.power l).mul (((h₁.plus h₂ hp.two).plus h₃ hp.two))).relax ?_).le
  unfold fee rationalA rowExp alpha b₀
  have hw := s.start
  apply add_le_of_le_sub_left
  apply add_le_of_le_sub_left
  refine max_le ?_ (by linarith)
  apply add_le_of_le_sub_left
  exact max_le (by linarith) (by linarith)

theorem PhysicalData.span (s : Scale P U L l w)
    (h : PhysicalData U P C u v f g) (hC : Under P C fee)
    {I : Arc U} (hI : Strong I P w v)
    (hlen : I.right-I.left ≤ (P:ℝ)^(-0.00193:ℝ)*step U)
    {b : ℕ} {S : Finset ℤ} (hs : S ⊆ portion P U b) :
    Span I P l w (column L (velocity u v f g)) S := by
  intro m hm n hn x hx y hy
  have he := (h.slope_compare (y+node U n) (x+node U n) (m-n)).1
  rw [show x+node U n+node U (m-n) = x+node U m by rw [node_sub]; ring] at he
  have hc := (h.arc_compare s.toLarge hC s.start hI hy hx n).2
  rw [column,column,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (he.trans (add_le_add
    (add_le_add hc le_rfl) le_rfl)) (Nat.cast_nonneg L)).trans ?_
  exact span_budget s hC (arc_distance s hlen hy hx) (abs_nonneg _)
    (block_distance s (hs hm) (hs hn)) (abs_nonneg _)

end KAM.III.Cells
