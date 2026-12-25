import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Paper II, the class test and the endpoint calculation.
These lemmas concern the arithmetic exponent comparison. -/

noncomputable section
namespace KAM.II.ClassTest

def slack (τ r : ℝ) : ℝ := min 1 (r - 2*τ - 1)
def cross (τ A : ℝ) : ℝ := (2 + τ*A)/(A+2)
def criterion (τ r s : ℝ) : Prop := (τ-1-slack τ r)*(r-s) ≤ 2*slack τ r

theorem cross_iff {τ A η : ℝ} (hA : 0 < A) :
    cross τ A ≤ 1 + η ↔ (τ-1-η)*A ≤ 2*η := by
  rw [cross, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem cross_between {τ A : ℝ} (ht : 1 < τ) (ha : 0 < A) :
    1 < cross τ A ∧ cross τ A < τ := by
  unfold cross
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith

theorem criterion_iff {τ r s : ℝ} (hA : s < r) :
    criterion τ r s ↔ cross τ (r-s) ≤ 1 + slack τ r :=
  (cross_iff (sub_pos.mpr hA)).symm

theorem threshold {r : ℝ} (hr : 5 ≤ r) : criterion 2 r 0 ↔ 2 + Real.sqrt 14 ≤ r := by
  have hs : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have hnn := Real.sqrt_nonneg 14
  have hs' : Real.sqrt 14 ≤ 4 := by nlinarith
  unfold criterion slack
  rcases le_total r 6 with h | h
  · rw [min_eq_right (by linarith)]
    constructor
    · intro hx
      by_contra! he
      nlinarith [mul_pos (sub_pos.mpr he) (show 0 < Real.sqrt 14 + (r-2) by linarith)]
    · intro hx
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ Real.sqrt 14 + (r-2) by linarith)]
  · rw [min_eq_left (by linarith)]
    constructor <;> intro <;> linarith

/-- Strict failure leaves room to lower the rotation type and preserve the
failure, while gaining a genuinely negative exponent in the delay condition. -/
theorem strict_witness {τ r s : ℝ} (ht : 1 ≤ τ) (hr : 2*τ+1 ≤ r)
    (ha : 2*τ ≤ r-s) (hf : ¬ criterion τ r s) :
    ∃ u : ℝ, 1 < u ∧ u < τ ∧ 2*u < r-s ∧
      1 + slack u r < cross u (r-s) ∧ cross u (r-s) < u := by
  have ha' : 0 < r-s := by linarith
  have he : 0 ≤ slack τ r := le_min zero_le_one (by linarith)
  have ht' : 1 < τ := by
    by_contra! h
    apply hf
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith : τ - 1 - slack τ r ≤ 0)
      ha'.le).trans (by linarith)
  have hx : 1 + slack τ r < cross τ (r-s) :=
    lt_of_not_ge (fun h => hf ((cross_iff ha').mp h))
  have hc : Continuous (fun u => cross u (r-s) - (1 + slack u r)) := by
    unfold cross slack
    fun_prop (disch := positivity)
  have ho : IsOpen {u | 1 + slack u r < cross u (r-s)} := by
    simpa only [sub_pos] using
      (isOpen_lt continuous_const hc :
        IsOpen {u | 0 < cross u (r-s) - (1 + slack u r)})
  have hf' : {u | 1 + slack u r < cross u (r-s)} ∈ nhdsWithin τ (Set.Iio τ) :=
    nhdsWithin_le_nhds (ho.mem_nhds hx)
  obtain ⟨u,hu,h₁,h₂⟩ := (Filter.Eventually.and hf'
    (Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht'))
      self_mem_nhdsWithin)).exists
  change 1 < u at h₁
  change u < τ at h₂
  exact ⟨u,h₁,h₂,by linarith,hu,(cross_between h₁ ha').2⟩

end KAM.II.ClassTest
