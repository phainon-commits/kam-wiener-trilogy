import KAM.III.CellFolding

/-! Shift a periodized trace to any base point in a specified cell. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}


def indices (P : ℕ) := Icc (-(P:ℤ)) (P:ℤ)

theorem evaluate_outside (hp : 0 < P) (h : Inside F) (hy : y ∈ Set.Ioc (0:ℝ) (step P))
    (hi : i < 0 ∨ (P:ℤ) ≤ i) : F (y+node P i) = 0 := by
  apply h
  intro hx
  have hs := step_pos hp
  rcases hi with hi|hi
  · have hl := mul_le_mul_of_nonneg_right
      (show (i:ℝ) ≤ -1 by exact_mod_cast (show i ≤ -1 by omega)) hs.le
    unfold node at hx
    linarith only [hy.2,hx.1,hl]
  · have hl := mul_le_mul_of_nonneg_right (Int.cast_le.mpr hi : ((P:ℤ):ℝ) ≤ i) hs.le
    change node P P ≤ node P i at hl
    rw [last_node hp] at hl
    linarith only [hy.1,hx.2,hl]

theorem refold (hp : 0 < P) (h : Inside F) (hy : y ∈ Set.Ioc (0:ℝ) (step P))
    {r : ℕ} (hr : r < P) :
    pack P F y = ∑ j ∈ indices P, F (y+node P r+node P j) := by
  let f := fun i : ℕ => (i:ℤ)-r
  let S := (range P).image f
  have hs : S ⊆ indices P := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := mem_range.mp hi
    unfold f
    exact mem_Icc.mpr (by omega)
  rw [← sum_subset hs (f:=fun j => F (y+node P r+node P j)) ?_]
  · unfold S
    rw [sum_image (by intro i _ j _ hij; unfold f at hij; omega : Set.InjOn f ↑(range P))]
    refine sum_congr rfl fun i _ => ?_
    rw [add_assoc,← node_add,show (r:ℤ)+f i=i by unfold f; omega]
  intro i _ hi
  rw [add_assoc,← node_add]
  apply evaluate_outside hp h hy
  by_contra! he
  have ht : ((r:ℤ)+i).toNat < P := by omega
  exact hi (mem_image.mpr ⟨_,mem_range.mpr ht,by unfold f; omega⟩)

def cross (d : ℝ) (F G : ℝ → ℂ) :=
  ∫ x in (0:ℝ)..d, F x*conj (G x)

theorem poisson (hp : 0 < P) (hf : Field F) (hg : Field G) (hs : Inside F) :
    cross (step P) (pack P F) (pack P G) =
      ∑ j ∈ indices P, cross 1 (fun x => F (x+node P j)) G := by
  have hq (j : ℤ) := (hf.shift (node P j)).product hg.conjugate
  have he (j : ℤ) :
      cross 1 (fun x => F (x+node P j)) G =
        ∫ x in (0:ℝ)..step P, pack P (fun t => F (t+node P j)*conj (G t)) x :=
    (pack_integral hp (hq j)).symm
  simp_rw [he]
  rw [← intervalIntegral.integral_finsetSum (s:=indices P)
    (fun j _ => ((hq j).fold P).integrate _ _),cross,
    intervalIntegral.integral_of_le (step_pos hp).le,intervalIntegral.integral_of_le (step_pos hp).le]
  refine setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
  change pack P F x * conj (∑ r ∈ range P, G (x+node P r)) =
    ∑ j ∈ indices P, ∑ r ∈ range P, F (x+node P r+node P j)*conj (G (x+node P r))
  rw [map_sum,mul_sum,sum_comm (s:=indices P)]
  refine sum_congr rfl fun r hr => ?_
  rw [refold hp hs hx (mem_range.mp hr),sum_mul]

end KAM.III.Cells
