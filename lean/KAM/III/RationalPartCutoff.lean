import KAM.III.RationalSlopeJet
import KAM.III.RationalPart
import KAM.III.RationalAmplitude

noncomputable section
namespace KAM.III
open KAM.I.Strip Set Finset MeasureTheory

def rationalSlopeMask (u v : Seq) (U ν : ℕ) (n : ℤ) (s η : ℝ) (χ : ℝ → ℝ) (z : ℝ) : ℂ :=
  (χ (fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) ((n:ℝ)/U) s 0 z/η):ℂ)

theorem rationalSlopeMask_field (u v : Seq) (U ν : ℕ) (n : ℤ) (s η : ℝ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχB : ∀ x, |χ x| ≤ 1)
    (hD : Continuous (fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v)
      U ν ((ν:ℝ)/U) ((n:ℝ)/U) s 0)) :
    Cells.Field (rationalSlopeMask u v U ν n s η χ) :=
  ⟨(Complex.continuous_ofReal.comp (hχ.comp (hD.div_const η))).measurable,
    1,fun z => by simpa only [rationalSlopeMask,Complex.norm_real,Real.norm_eq_abs] using hχB _⟩

def rationalMaskedChunk {U : ℕ} (J : Cells.Chunk U) (a : ℝ → ℝ) (u v Jt Jd : Seq)
    (L : ℝ) (P ν : ℕ) (C w : ℝ) (χ : ℝ → ℝ) (η : ℤ → ℝ) (z : ℝ) : ℂ :=
  ∑ j ∈ Cells.nearby P U ν C w, ∑ n ∈ Cells.pairs J.members ν,
    rationalSlopeMask u v U ν n (Cells.shift P U ν j) (η j) χ z *
      rationalNearKernel J.arc a (Flow.liftJet u 0) v Jt Jd L ν n (Cells.shift P U ν j) z

theorem rational_chunk_cutoff_error {U P ν : ℕ} (J : Cells.Chunk U)
    {a : ℝ → ℝ} {u v Jt Jd : Seq} {L C w : ℝ}
    (F G : ℤ → ℤ → ℝ → ℂ)
    (hF : ∀ j n, Cells.Field (F j n)) (hG : ∀ j n, Cells.Field (G j n))
    (hEq : ∀ z,
      rationalChunkKernel J a (Flow.liftJet u 0) v Jt Jd L P ν C w z =
        ∑ j ∈ Cells.nearby P U ν C w, ∑ n ∈ Cells.pairs J.members ν, F j n z) :
    ‖∫ z in (0:ℝ)..1, (rationalChunkKernel J a (Flow.liftJet u 0) v Jt Jd L P ν C w z-
      ∑ j ∈ Cells.nearby P U ν C w, ∑ n ∈ Cells.pairs J.members ν, G j n z)‖ ≤
    ∑ j ∈ Cells.nearby P U ν C w, ∑ n ∈ Cells.pairs J.members ν,
      ‖∫ z in (0:ℝ)..1, (F j n z-G j n z)‖ := by
  classical
  let K j n := fun z => F j n z-G j n z
  have hK j n : IntervalIntegrable (K j n) volume 0 1 :=
    ((hF j n).integrate _ _).sub ((hG j n).integrate _ _)
  have hEq' : (fun z => rationalChunkKernel J a (Flow.liftJet u 0) v Jt Jd L P ν C w z-
      ∑ j ∈ Cells.nearby P U ν C w, ∑ n ∈ Cells.pairs J.members ν, G j n z) =
      fun z => ∑ j ∈ Cells.nearby P U ν C w, ∑ n ∈ Cells.pairs J.members ν, K j n z := by
    funext z
    simp only [hEq,Finset.sum_sub_distrib,K]
  rw [hEq',intervalIntegral.integral_finsetSum (fun j _ => by
    rw [show (fun z => ∑ n ∈ Cells.pairs J.members ν, K j n z) =
      ∑ n ∈ Cells.pairs J.members ν, K j n from by funext z; simp]
    exact IntervalIntegrable.sum (Cells.pairs J.members ν) (fun n _ => hK j n))]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun j _ => ?_))
  rw [intervalIntegral.integral_finsetSum (fun n _ => hK j n)]
  exact norm_sum_le _ _

end KAM.III
