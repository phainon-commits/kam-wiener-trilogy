import Mathlib.Algebra.Field.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! The contact argument for degree-one lifts on the real line. -/

open Set MeasureTheory

namespace KAM.I

structure LiftSolution (ω : ℝ) (F h : ℝ → ℝ) : Prop where
  cont : Continuous h
  degree : ∀ x, h (x + 1) = h x + 1
  eqn : ∀ x, h (x + ω) + h (x - ω) - 2 * h x = F (h x)
  mean : (∫ x in (0:ℝ)..1, h x - x) = 0

theorem mean_shift {v : ℝ → ℝ} (hc : Continuous v) (hp : Function.Periodic v 1) (c : ℝ) :
    (∫ x in (0:ℝ)..1, v (x + c)) = ∫ x in (0:ℝ)..1, v x := by
  have adj (a b d : ℝ) := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a b (μ := volume)) (hc.intervalIntegrable b d)
  have ht := intervalIntegral.integral_comp_add_right (a := 0) (b := c) v 1
  simp only [hp _, zero_add, add_comm c (1:ℝ)] at ht
  rw [intervalIntegral.integral_comp_add_right, zero_add]
  linarith [adj 0 1 (1 + c), adj 0 c (1 + c)]

namespace LiftSolution

variable {ω : ℝ} {F h H : ℝ → ℝ}

theorem periodic (hh : LiftSolution ω F h) :
    Function.Periodic (fun x => h x - x) 1 := by
  intro x
  simp only [hh.degree, add_sub_add_right_eq_sub]

theorem onto (hh : LiftSolution ω F h) : Function.Surjective h := by
  intro y
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico zero_lt_one y (h 0)
  have hy : y + n • (1:ℝ) ∈ Icc (h 0) (h 1) := by
    have h1 := hh.degree 0
    rw [zero_add] at h1
    exact ⟨hn.1, h1.symm ▸ hn.2.le⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc zero_le_one hh.cont.continuousOn hy
  refine ⟨x - n • (1:ℝ), ?_⟩
  have he := hh.periodic.sub_zsmul_eq (x := x) n
  linarith

theorem contact (hh : LiftSolution ω F h) (hmono : StrictMono h)
    (hH : LiftSolution ω F H) :
    ∃ c a : ℝ, H a = h (a + c) ∧ ∀ x, H x ≤ h (x + c) := by
  let e := hmono.orderIsoOfSurjective h hh.onto
  let f : ℝ → ℝ := fun x => e.symm (H x) - x
  have he (x) : h (e.symm x) = x := e.apply_symm_apply _
  have hc : Continuous f := (e.symm.continuous.comp hH.cont).sub continuous_id
  have hp : Function.Periodic f 1 := by
    intro x
    have he' : e.symm (H (x + 1)) = e.symm (H x) + 1 := by
      apply hmono.injective
      rw [he, hh.degree, he, hH.degree]
    simp only [f, he', add_sub_add_right_eq_sub]
  obtain ⟨a, _, ha⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.continuousOn
  refine ⟨f a, a, ?_, ?_⟩
  · rw [show a + f a = e.symm (H a) by unfold f; ring, he]
  intro x
  obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ zero_lt_one x
  have hm : f x ≤ f a := hxy.symm ▸ ha (Ico_subset_Icc_self hy)
  calc
    H x = h (e.symm (H x)) := (he _).symm
    _ ≤ h (x + f a) := hmono.monotone (by change e.symm (H x) - x ≤ _ at hm; linarith)

theorem neighbors (hh : LiftSolution ω F h) (hH : LiftSolution ω F H)
    {c : ℝ} (hbound : ∀ x, H x ≤ h (x + c)) {x : ℝ} (hx : H x = h (x + c)) :
    H (x + ω) = h (x + ω + c) ∧ H (x - ω) = h (x - ω + c) := by
  have h₁ := hh.eqn (x + c)
  have h₂ := hH.eqn x
  rw [hx] at h₂
  rw [show x + c + ω = x + ω + c by ring, show x + c - ω = x - ω + c by ring] at h₁
  constructor <;> linarith [hbound (x + ω), hbound (x - ω)]

theorem shift_zero (hh : LiftSolution ω F h) (hH : LiftSolution ω F H)
    {c : ℝ} (he : ∀ x, H x = h (x + c)) : c = 0 := by
  have hc : Continuous (fun x => h x - x) := hh.cont.sub continuous_id
  have ht := mean_shift hc hh.periodic c
  have hm := hH.mean
  have hf : (fun x => H x - x) = fun x => (h (x + c) - (x + c)) + c := by
    funext x
    rw [he]
    ring
  have hc' : Continuous (fun x => h (x + c) - (x + c)) := hc.comp (continuous_id.add continuous_const)
  rw [hf, intervalIntegral.integral_add
    (hc'.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const] at hm
  simpa [ht, hh.mean] using hm

theorem unique_dense (hω : Dense (AddSubgroup.closure {ω, (1:ℝ)} : Set ℝ))
    (hh : LiftSolution ω F h) (hmono : StrictMono h) (hH : LiftSolution ω F H) : H = h := by
  obtain ⟨c, a, ha, hb⟩ := hh.contact hmono hH
  let Z := {z : ℝ | H (a + z) = h (a + z + c)}
  have hZ : IsClosed Z := isClosed_eq (hH.cont.comp (continuous_const.add continuous_id))
    (hh.cont.comp ((continuous_const.add continuous_id).add continuous_const))
  have hsub : (AddSubgroup.closure {ω, (1:ℝ)} : Set ℝ) ⊆ Z := by
    intro z hz
    change z ∈ AddSubgroup.closure {ω, (1:ℝ)} at hz
    refine AddSubgroup.closure_induction_left (p := fun y _ => y ∈ Z) ?_ ?_ ?_ hz
    · simpa [Z] using ha
    · intro b hmem y _ hy
      change H (a + y) = h (a + y + c) at hy
      change H (a + (b + y)) = h (a + (b + y) + c)
      rw [add_comm b y, ← add_assoc]
      rcases Set.mem_insert_iff.mp hmem with rfl | h1
      · exact (hh.neighbors hH hb hy).1
      · obtain rfl := Set.mem_singleton_iff.mp h1
        rw [hH.degree, hy, add_right_comm (a + y), hh.degree]
    · intro b hmem y _ hy
      change H (a + y) = h (a + y + c) at hy
      change H (a + (-b + y)) = h (a + (-b + y) + c)
      rw [add_comm (-b) y, ← add_assoc, ← sub_eq_add_neg]
      rcases Set.mem_insert_iff.mp hmem with rfl | h1
      · exact (hh.neighbors hH hb hy).2
      · obtain rfl := Set.mem_singleton_iff.mp h1
        have e₁ := hH.degree (a + y - 1)
        have e₂ := hh.degree (a + y - 1 + c)
        rw [sub_add_cancel] at e₁
        rw [show a + y - 1 + c + 1 = a + y + c by ring] at e₂
        linarith
  have he (x : ℝ) : H x = h (x + c) := by
    have hz := closure_minimal hsub hZ (hω (x - a))
    simpa [Z] using hz
  obtain rfl := hh.shift_zero hH he
  exact funext fun x => by simpa using he x

end LiftSolution
end KAM.I
