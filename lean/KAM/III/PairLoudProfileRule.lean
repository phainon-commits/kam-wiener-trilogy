import KAM.III.PairLoudDifferenceTrace

noncomputable section
namespace KAM.III.History.Loud
open Finset UnitAddTorus KAM.I KAM.I.Strip MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem BoundedJets.order {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : ℝ} {f : E → F} {m n : ℕ}
    (h : BoundedJets m B f) (hn : n ≤ m) : BoundedJets n B f := by
  induction m generalizing n f B with
  | zero =>
    obtain rfl : n=0 := Nat.eq_zero_of_le_zero hn
    exact h
  | succ m ih =>
    cases n with
    | zero => exact h.1
    | succ n =>
      exact ⟨h.1,h.2.1,fun v => ih (h.2.2 v) (Nat.le_of_succ_le_succ hn)⟩

/-- The smooth-profile restriction rule, in a fixed derivative norm. -/
theorem Fourier_trace_of_jets {d : ℕ} (F : C(UnitAddTorus (Fin d),ℂ)) (ν : Fin d → ℤ)
    {B R J : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hR' : R ≤ 6) (hJ : 1 ≤ J)
    (hν : ∀ i, |(ν i:ℝ)| ≤ J) (hjet : BoundedJets (8*d) B (F ∘ toTorus)) :
    ∃ a : Seq, Wiener.Mem (Wiener.weight R) a ∧
      Wiener.size (Wiener.weight R) a ≤ J^R*profileFourierConstant d R*B ∧
      ∀ x : ℝ, eval a x = F (realTrace ν x) := by
  apply Fourier_trace_of_decay F ν hB hR hR' hJ hν
  let a := List.finRange d
  have ha : a.Nodup := List.nodup_finRange _
  have hall : ∀ i, i ∈ a := List.mem_finRange
  apply decay_of_coordinate_differences F.continuous hB a ha hall
  intro n x
  obtain ⟨y,rfl⟩ := toTorus_surj x
  rw [← realSteps_map,torus_diffList_eq]
  have hl : (realSteps n a).length ≤ 8*d := by simpa [a] using realSteps_length n a
  have hh := differences_control (realSteps n a) (hjet.order hl) y
  refine hh.trans (mul_le_mul_of_nonneg_left ((realSteps_product n a).trans_eq ?_) hB)
  rw [← List.prod_toFinset _ ha]
  congr 1
  ext i
  simp [hall i]

end KAM.III.History.Loud
