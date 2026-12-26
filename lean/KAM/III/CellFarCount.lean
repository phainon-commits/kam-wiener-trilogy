import KAM.III.CellFar

/-! Integer grid counts and the minimum nonzero separation for the zero lag. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow
variable {p M w l q r z : ℝ} {S R : Finset ℤ} {A H G B : ℝ → ℝ}

variable {ι : Type*} {T : Finset ι} {J : ι → Chunk U}

variable {C δ t : ℝ} {ν : ℕ} {I : Arc U}


theorem far_lower (hp : Large P) (hC : 1 ≤ C) (hj : j ∈ indices P)
    (hn : j ∉ nearby P U ν C w) :
    (P:ℝ)^(-1:ℝ) ≤ |shift P U ν j| := by
  have hP := hp.pos
  rw [Real.rpow_neg hP.le,Real.rpow_one,inv_eq_one_div]
  by_cases hv : ν=0
  · subst ν
    simp only [nearby,if_true,mem_singleton] at hn
    have hi : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast (show 1 ≤ |j| from Int.add_one_le_of_lt (abs_pos.mpr hn))
    rw [shift,node_eq,node_eq]
    simp only [Nat.cast_zero,Int.cast_zero,zero_div,sub_zero,abs_div,abs_of_pos hP]
    exact div_le_div_of_nonneg_right hi hP.le
  rw [nearby,if_neg hv] at hn
  have h₁ : closeRadius P U ν C w ≤ |shift P U ν j| :=
    le_of_not_ge (fun h' => hn (mem_filter.mpr ⟨hj,h'⟩))
  refine le_trans ?_ h₁
  unfold closeRadius
  refine (div_le_div_of_nonneg_right hC hP.le).trans (le_add_of_nonneg_right ?_)
  have hC' := zero_le_one.trans hC
  rw [node_eq,Int.cast_natCast]
  positivity

theorem shift_span (hp : Large P) (i j : ℤ) (U ν : ℕ) :
    |(i:ℝ)-j| = (P:ℝ)* |shift P U ν i-shift P U ν j| := by
  rw [shift,shift,sub_sub_sub_cancel_right,node_eq,node_eq,← sub_div,abs_div,abs_of_pos hp.pos,
    mul_div_cancel₀ _ hp.pos.ne']

theorem shift_count (hp : Large P) (ha : -1 ≤ a)
    (hs : ∀ j ∈ S, |shift P U ν j| ≤ (P:ℝ)^a) :
    (S.card:ℝ) ≤ (P:ℝ)^(1+a+0.000001) := by
  have hd := (Under.base hp.one).mul ((hp.power a).plus (hp.power a) hp.two)
  refine (integer_grid_card hd.nn ?_).trans ((hd.plus hp.unit hp.two).relax ?_).le
  · intro i hi j hj
    rw [shift_span hp i j U ν]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add (hs i hi) (hs j hj))) hp.pos.le
  rw [max_self]
  unfold fee
  rw [max_eq_left (by linarith)]
  linarith

end KAM.III.Cells
