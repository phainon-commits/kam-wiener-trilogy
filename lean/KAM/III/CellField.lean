import KAM.III.PositiveBessel
import KAM.III.SignedAverage

/-! Bounded measurable traces, including half-open restrictions of individual arcs. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}


structure Field (F : ℝ → ℂ) : Prop where
  meas : Measurable F
  bounded : ∃ M : ℝ, ∀ x, ‖F x‖ ≤ M

def Inside (F : ℝ → ℂ) := ∀ x, x ∉ Set.Ioc (0:ℝ) 1 → F x = 0

def clip (a b : ℝ) (F : ℝ → ℂ) := (Set.Ioc a b).indicator F

namespace Field

theorem restrict (h : Field F) (a b : ℝ) : Field (clip a b F) := by
  obtain ⟨M,hM⟩ := h.bounded
  refine ⟨h.meas.indicator measurableSet_Ioc,M,fun x => ?_⟩
  by_cases hx : x ∈ Set.Ioc a b
  · rw [clip,Set.indicator_of_mem hx]
    exact hM x
  rw [clip,Set.indicator_of_notMem hx,norm_zero]
  exact (norm_nonneg _).trans (hM x)

theorem product (h : Field F) (g : Field G) : Field (fun x => F x * G x) := by
  obtain ⟨M,hM⟩ := h.bounded
  obtain ⟨R,hR⟩ := g.bounded
  refine ⟨h.meas.mul g.meas,M*R,fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hM x) (hR x) (norm_nonneg _) ((norm_nonneg _).trans (hM x))

theorem conjugate (h : Field F) : Field (fun x => conj (F x)) := by
  obtain ⟨M,hM⟩ := h.bounded
  exact ⟨Complex.continuous_conj.measurable.comp h.meas,M,fun x => by simpa using hM x⟩

theorem shift (h : Field F) (a : ℝ) : Field (fun x => F (x+a)) := by
  obtain ⟨M,hM⟩ := h.bounded
  exact ⟨h.meas.comp (measurable_id.add_const a),M,fun x => hM _⟩

theorem total {ι : Type*} {J : Finset ι} {f : ι → ℝ → ℂ}
    (h : ∀ i ∈ J, Field (f i)) : Field (fun x => ∑ i ∈ J, f i x) := by
  classical
  have he (i : ι) : ∃ M : ℝ, ∀ x, i ∈ J → ‖f i x‖ ≤ M := by
    by_cases hi : i ∈ J
    · obtain ⟨M,hM⟩ := (h i hi).bounded
      exact ⟨M,fun x _ => hM x⟩
    exact ⟨0,fun x hi' => False.elim (hi hi')⟩
  choose M hM using he
  exact ⟨Finset.measurable_fun_sum _ (fun i hi => (h i hi).meas),
    ∑ i ∈ J, M i,fun x => (norm_sum_le ..).trans (sum_le_sum (fun i hi => hM i x hi))⟩

theorem integrate (h : Field F) (a b : ℝ) : IntervalIntegrable F volume a b := by
  obtain ⟨M,hM⟩ := h.bounded
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (measure_Ioc_lt_top (a:=min a b) (b:=max a b)).ne (C:=M)).mono'
    h.meas.aestronglyMeasurable (Filter.Eventually.of_forall hM)

theorem lp (h : Field F) (a b : ℝ) : MemLp F 2 (volume.restrict (Set.Ioc a b)) := by
  obtain ⟨M,hM⟩ := h.bounded
  let : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact MemLp.of_bound h.meas.aestronglyMeasurable M (Filter.Eventually.of_forall hM)

theorem square (h : Field F) (a b : ℝ) :
    IntervalIntegrable (fun x => ‖F x‖^2) volume a b := by
  have he := (h.product h.conjugate).integrate a b
  simpa only [norm_mul, Complex.norm_conj, sq] using he.norm

theorem char (i : ℤ) : Field (fun x : ℝ => wave i x) :=
  ⟨(wave_continuous i).measurable,1,fun x =>
    by simpa [Strip.weight] using wave_norm (show |(x:ℂ).im| ≤ 0 by simp) i⟩

end Field
end KAM.III.Cells
