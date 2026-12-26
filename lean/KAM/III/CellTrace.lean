import KAM.III.CellRows

/-! Half-open fast arcs and recovery of the original oscillatory integrals. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}


structure Arc (U : ℕ) where
  left : ℝ
  right : ℝ
  start : 0 ≤ left
  order : left ≤ right
  last : right ≤ step U

def cells (U : ℕ) := Ico (0:ℤ) U

theorem limits (hU : 0 < U) (hn : n ∈ cells U) :
    0 ≤ node U n ∧ node U n+step U ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
  refine ⟨mul_nonneg (by exact_mod_cast h₁) (step_pos hU).le,?_⟩
  have h := mul_le_mul_of_nonneg_right
    (Int.cast_le.mpr (Int.add_one_le_of_lt h₂) : ((n+1:ℤ):ℝ) ≤ (U:ℤ)) (step_pos hU).le
  change node U (n+1) ≤ node U U at h
  simpa only [node_add,last_node hU,show node U 1 = step U by simp [node]] using h

namespace Arc
variable (I : Arc U) (A H : ℝ → ℝ)
def trace (n : ℤ) := clip (I.left+node U n) (I.right+node U n)
    (fun x => (A (x-node U n):ℂ)*waveR (H x))

theorem field (n : ℤ) (hA : Continuous A) (hH : Continuous H)
    (ha : ∀ x, |A x| ≤ 1) : Field (I.trace A H n) := by
  apply Field.restrict
  refine ⟨?_,1,fun x => by simp only [norm_mul,waveR_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]; exact ha _⟩
  exact (Complex.continuous_ofReal.comp (hA.comp (continuous_id.sub (continuous_const (y:=node U n))))).measurable.mul
    ((wave_continuous 1).comp hH).measurable

theorem edges (hU : 0 < U) (hn : n ∈ cells U) :
    0 ≤ I.left+node U n ∧ I.right+node U n ≤ 1 := by
  have h := limits hU hn
  exact ⟨add_nonneg I.start h.1,by linarith only [I.last,h.2]⟩

theorem inside (hU : 0 < U) (hn : n ∈ cells U) : Inside (I.trace A H n) := by
  intro x hx
  apply Set.indicator_of_notMem
  have h := I.edges hU hn
  exact fun h' => hx ⟨h.1.trans_lt h'.1,h'.2.trans h.2⟩

theorem pairing (hU : 0 < U) (hn : n ∈ cells U) (F : ℝ → ℂ) :
    cross 1 F (I.trace A H n) =
      ∫ u in I.left..I.right, F (u+node U n)*conj ((A u:ℂ)*waveR (H (u+node U n))) := by
  let S := Set.Ioc (I.left+node U n) (I.right+node U n)
  let f := fun x => F x*conj ((A (x-node U n):ℂ)*waveR (H x))
  have he : (fun x => F x*conj (I.trace A H n x)) = S.indicator f := by
    funext x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, trace, clip,Set.indicator_of_mem hx]
    rw [Set.indicator_of_notMem hx, trace, clip,Set.indicator_of_notMem hx,map_zero,mul_zero]
  have he' : Set.Ioc (0:ℝ) 1 ∩ S = S := by
    have h := I.edges hU hn
    exact Set.inter_eq_self_of_subset_right (fun _ hx => ⟨h.1.trans_lt hx.1,hx.2.trans h.2⟩)
  rw [cross,he,intervalIntegral.integral_of_le zero_le_one,setIntegral_indicator
    (show MeasurableSet S from measurableSet_Ioc),he']
  unfold S
  rw [← intervalIntegral.integral_of_le (add_le_add_left I.order (node U n)),
    ← intervalIntegral.integral_comp_add_right]
  simp only [f,add_sub_cancel_right]

end Arc
end KAM.III.Cells
