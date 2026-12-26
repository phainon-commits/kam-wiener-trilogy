import KAM.III.CellAverage

/-! The first cell average integrates signed correlations before taking absolute values. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}


variable {S T : Finset ℤ} {A : ℤ → ℝ → ℂ}
def signed (d : ℝ) (S : Finset ℤ) (A : ℤ → ℝ → ℂ) (ν : ℤ) :=
  ∫ x in (0:ℝ)..d, lag S A ν x

theorem signed_symm (hd : 0 ≤ d) (hs : ∀ i ∉ S, ∀ x, A i x = 0) (ν : ℤ) :
    signed d S A (-ν) = conj (signed d S A ν) := by
  unfold signed
  simp_rw [lag_symm hs,intervalIntegral.integral_of_le hd]
  exact integral_conj

theorem re_int (h : Field F) (d : ℝ) :
    IntervalIntegrable (fun x => (F x).re) volume 0 d :=
  ⟨(h.integrate _ _).1.re,(h.integrate _ _).2.re⟩

theorem int_re (hd : 0 ≤ d) (h : Field F) :
    (∫ x in (0:ℝ)..d, (F x).re) = (∫ x in (0:ℝ)..d, F x).re := by
  rw [intervalIntegral.integral_of_le hd,intervalIntegral.integral_of_le hd]
  exact integral_re (h.integrate 0 d).1

theorem lag_integral {ν : ℤ} (hd : 0 ≤ d) (ha : ∀ i, Field (A i)) :
    (∫ x in (0:ℝ)..d, (lag S A ν x).re) ≤ ‖signed d S A ν‖ := by
  rw [int_re hd (lag_field ha S ν)]
  exact Complex.re_le_norm _

theorem integrated_cauchy (hd : 0 ≤ d) (ha : ∀ i, Field (A i))
    (hs : ∀ i ∉ S, ∀ x, A i x = 0)
    (hT : ∀ k ∈ range D, S.map (shiftEmbedding k) ⊆ T) :
    (D:ℝ)^2*(∫ x in (0:ℝ)..d, ‖∑ j ∈ S, A j x‖^2) ≤
      (T.card:ℝ)*(∑ k ∈ range D, ∑ l ∈ range D, ‖signed d S A ((k:ℤ)-l)‖) := by
  let B (k l : ℕ) (x : ℝ) := (lag S A ((k:ℤ)-l) x).re
  have hi (k l : ℕ) : IntervalIntegrable (B k l) volume 0 d := re_int (lag_field ha _ _) d
  have hj (k : ℕ) : IntervalIntegrable (fun x => ∑ l ∈ range D, B k l x) volume 0 d := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum (range D) (fun l _ => hi k l)
  have hk : IntervalIntegrable (fun x => ∑ k ∈ range D, ∑ l ∈ range D, B k l x) volume 0 d := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum (range D) (fun k _ => hj k)
  have hF := Field.total (J:=S) (f:=A) (fun i _ => ha i)
  have hc (x : ℝ) : (D:ℝ)^2*‖∑ j ∈ S, A j x‖^2 ≤
      (T.card:ℝ)*(∑ k ∈ range D, ∑ l ∈ range D, B k l x) := by
    simpa only [card_range,B,lag] using! shifted_cells_real (a:=fun i => A i x)
      (fun i : ℕ => (i:ℤ)) (range D) (fun i hi => hs i hi x) hT
  have hl := intervalIntegral.integral_mono_on hd ((hF.square 0 d).const_mul ((D:ℝ)^2))
    (hk.const_mul (T.card:ℝ)) (fun x _ => hc x)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (s:=range D) (fun k _ => hj k)] at hl
  refine hl.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun k _ => ?_)) (Nat.cast_nonneg _))
  rw [intervalIntegral.integral_finsetSum (s:=range D) (fun l _ => hi k l)]
  exact sum_le_sum (fun l _ => lag_integral hd ha)

end KAM.III.Cells
