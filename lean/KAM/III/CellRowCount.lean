import KAM.III.CellCarrier

/-! Counting the enlarged halo uses only a diameter bound on slopes. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow
variable {p M w l q r z : ℝ} {S R : Finset ℤ} {A H G B : ℝ → ℝ}


def Span (I : Arc U) (p l w : ℝ) (G : ℝ → ℝ) (S : Finset ℤ) :=
  ∀ n ∈ S, ∀ k ∈ S, ∀ x ∈ Set.Icc I.left I.right, ∀ y ∈ Set.Icc I.left I.right,
    |G (x+node U n)-G (y+node U k)| ≤ p^(rowExp l w+1-0.000001)

theorem guarded_grid_card (hp : Large p) (ha : 0 ≤ a)
    (h : ∀ i ∈ S, ∀ j ∈ S, p* |(i:ℝ)-j| ≤ p^(a+1)) : (S.card:ℝ) ≤ p^(a+fee) := by
  have ho := hp.pos
  have he : ∀ i ∈ S, ∀ j ∈ S, |(i:ℝ)-j| ≤ p^a := by
    intro i hi j hj
    apply (mul_le_mul_iff_right₀ ho).mp
    have ht := h i hi j hj
    rwa [Real.rpow_add ho,Real.rpow_one,mul_comm (p^a)] at ht
  refine (integer_grid_card (Real.rpow_nonneg ho.le _) he).trans ?_
  exact (((hp.power a).plus hp.unit hp.two).relax
    (by rw [max_eq_left ha,add_comm])).le

theorem span_triangle {u v a b z r : ℝ} (ha : |u-a| ≤ r) (hb : |v-b| ≤ r)
    (h : |u-v| ≤ z) : |a-b| ≤ r+z+r := by
  apply abs_le.mpr
  rcases abs_le.mp ha with ⟨ha,hb'⟩
  rcases abs_le.mp hb with ⟨hc,hd⟩
  rcases abs_le.mp h with ⟨he,hf⟩
  constructor <;> linarith

theorem Arc.row_count (I : Arc U) (s : Scale P U L l w) (hs : Span I P l w G S) (R : Finset ℤ) :
    ((I.rowsOn P G S R).card:ℝ) ≤ (P:ℝ)^(rowExp l w) := by
  have hp := s.toLarge
  rw [show rowExp l w = (rowExp l w-fee)+fee by ring]
  apply guarded_grid_card hp (by linarith [s.span,show fee=0.00000005 from rfl])
  intro i hi j hj
  obtain ⟨n,hn,x,hx,hxi⟩ := (I.row_mem.mp hi).2
  obtain ⟨k,hk,y,hy,hyj⟩ := (I.row_mem.mp hj).2
  have hf := span_triangle hxi hyj (hs n hn k hk x hx y hy)
  rw [← mul_sub,abs_mul,abs_of_pos hp.pos] at hf
  refine hf.trans ?_
  have h₁ := hp.power 1.35
  have h₂ := hp.power (rowExp l w+1-0.000001)
  apply (((h₁.plus h₂ hp.two).plus h₁ hp.two).relax ?_).le
  unfold fee
  rw [max_eq_right (by linarith [s.span] : (1.35:ℝ) ≤ rowExp l w+1-0.000001)]
  rw [max_eq_left (by linarith [s.span])]
  linarith

end KAM.III.Cells
