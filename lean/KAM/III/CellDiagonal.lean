import KAM.III.CellPlan

/-! The exact diagonal costs at most the lengths of the masked arcs. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow
variable {p M w l q r z : ℝ} {S R : Finset ℤ} {A H G B : ℝ → ℝ}

variable {ι : Type*} {T : Finset ι} {J : ι → Chunk U}

variable {C δ t : ℝ} {ν : ℕ} {I : Arc U}


theorem Arc.diagonal (I : Arc U) (H : ℝ → ℝ) (ha : Weight A M) (P : ℕ) (n : ℤ) :
    ‖I.integral A H P 0 0 n‖ ≤ step U := by
  have hz : shift P U 0 0 = 0 := by simp [shift,node]
  have hl : I.lo 0 = I.left := by simp [lo]
  have hu : I.hi 0 = I.right := by simp [hi,hl,max_eq_right I.order]
  rw [integral,hz,hl,hu]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) ?_).trans ?_
  · intro x _
    rw [kernel,norm_mul,waveR_norm,mul_one,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul (ha.bound _) (ha.bound _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [one_mul,abs_of_nonneg (sub_nonneg.mpr I.order)]
  exact (sub_le_self _ I.start).trans I.last

theorem near_diagonal (s : Scale P U L l w) (hv : Valid T J P l w G D) (H : ℝ → ℝ)
    (ha : Weight A M) (C : ℝ) :
    nearSum T J A H P 0 C w ≤ (P:ℝ)^(0.002:ℝ) := by
  have hp := s.toLarge
  simp only [nearSum,nearby,if_true,sum_singleton]
  refine (hp.sum hv.1 (b:=0.430001+ -0.4999999) ?_).trans (hp.raise (by norm_num))
  intro i hi
  have hk := (Nat.cast_le (α:=ℝ)).mpr (card_le_card
    (show pairs (J i).members 0 ⊆ (J i).members from filter_subset ..))
  exact (norm_sum_le ..).trans (hp.sum (hk.trans (hv.2 i hi).2.2.2.1)
    (fun n _ => ((J i).arc.diagonal H ha P n).trans s.length))

end KAM.III.Cells
