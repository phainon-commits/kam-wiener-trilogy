import KAM.III.CellReplacement
import KAM.III.Bright

/-! Linearity for a finite partition of unity; only finite row sets occur here. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}

variable {M E R K : ℝ} {A : ℝ → ℝ} {I : Arc U} {cls : ℤ → Fin 8} {i₀ : Fin 8}

open KAM.III.Positive
variable {H H₀ : ℝ → ℝ} {S : Finset ℤ}


theorem integrand_cont (h : Continuous H) (ha : Continuous A) (L : ℕ) (i : ℤ) :
    Continuous (integrand H A L i) :=
  ((Complex.continuous_ofReal.comp ha).mul ((wave_continuous 1).comp
    (continuous_const.mul h))).mul (wave_continuous (-i))

theorem split_coefficient {m : ℕ} {W : ℕ → ℝ → ℝ} (h : Continuous H)
    (ha : Continuous A) (hw : ∀ i < m, Continuous (W i))
    (he : ∀ x, A x + ∑ i ∈ range m, W i x = 1)
    (L : ℕ) (k : ℤ) :
    coefficient H (fun _ => 1) L k =
      coefficient H A L k + ∑ i ∈ range m, coefficient H (W i) L k := by
  have hi (i : ℕ) (hi : i ∈ range m) := (integrand_cont h (hw i (mem_range.mp hi)) L k).intervalIntegrable
    (μ:=volume) 0 1
  have hj := (integrand_cont h ha L k).intervalIntegrable (μ:=volume) 0 1
  have hs : Continuous (fun x => ∑ i ∈ range m, integrand H (W i) L k x) :=
    continuous_finsetSum _ (fun i h' => integrand_cont h (hw i (mem_range.mp h')) L k)
  unfold coefficient
  rw [← intervalIntegral.integral_finsetSum hi,← intervalIntegral.integral_add hj (hs.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr ?_
  intro x _
  dsimp only [integrand]
  rw [← sum_mul,← sum_mul,← add_mul,← add_mul,← Complex.ofReal_sum,← Complex.ofReal_add,he]

theorem split_mass {m : ℕ} {W : ℕ → ℝ → ℝ} (h : Continuous H)
    (ha : Continuous A) (hw : ∀ i < m, Continuous (W i))
    (he : ∀ x, A x + ∑ i ∈ range m, W i x = 1)
    (P L : ℕ) :
    mass P L H (fun _ => 1) ≤ mass P L H A + ∑ i ∈ range m, mass P L H (W i) := by
  unfold mass
  rw [sum_comm (s:=range m),← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [split_coefficient h ha hw he]
  exact (norm_add_le ..).trans (add_le_add le_rfl (norm_sum_le ..))

end KAM.III.Cells
