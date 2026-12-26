import KAM.III.PairLoudProfileWeight

noncomputable section
namespace KAM.III.History.Loud
open UnitAddTorus KAM.I KAM.I.Strip MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def realTrace {d : ℕ} (ν : Fin d → ℤ) (x : ℝ) : UnitAddTorus (Fin d) :=
  fun i => (((ν i:ℝ)*x:ℝ):AddCircle (1:ℝ))

/-- Collapse the actual Fourier series of a profile, retaining every alias. -/
theorem Fourier_trace_of_decay {d : ℕ} (F : C(UnitAddTorus (Fin d),ℂ)) (ν : Fin d → ℤ)
    {B R J : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hR' : R ≤ 6) (hJ : 1 ≤ J)
    (hν : ∀ i, |(ν i:ℝ)| ≤ J)
    (hcoeff : ∀ n, ‖mFourierCoeff F n‖ ≤ B*∏ i, (majorant (n i)^8)⁻¹) :
    ∃ a : Seq, Wiener.Mem (Wiener.weight R) a ∧
      Wiener.size (Wiener.weight R) a ≤ J^R*profileFourierConstant d R*B ∧
      ∀ x : ℝ, eval a x = F (realTrace ν x) := by
  let f : (Fin d → ℤ) → ℂ := mFourierCoeff F
  obtain ⟨hs,hbound⟩ := profileFourier_weight hB hR hR' hcoeff
  have hs₀ : Summable fun n => ‖f n‖ := hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact Real.one_le_rpow (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hR)
  obtain ⟨hm,hsize⟩ := collapse_wiener (ν:=ν) hJ hR hν hs
  refine ⟨collapse (latticeFrequency ν) f,hm,?_,?_⟩
  · exact (hsize.trans (mul_le_mul_of_nonneg_left hbound (by positivity))).trans_eq (by ring)
  · intro x
    rw [collapse_eval hs₀]
    have H := hasSum_mFourier_series_apply_of_summable hs₀.of_norm (realTrace ν x)
    rw [← H.tsum_eq]
    apply tsum_congr
    intro n
    rw [smul_eq_mul,show mFourier n (realTrace ν x)=wave (latticeFrequency ν n) x from trace_wave ν n x]

end KAM.III.History.Loud
