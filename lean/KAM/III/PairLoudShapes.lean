import KAM.III.PairLoudFour
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace KAM.III.History.LoudPhase
open Filter Set
open scoped Topology

def periodize (f : ℝ → ℝ) (x : ℝ) : ℝ := f (Int.fract x)

theorem periodize_periodic (f : ℝ → ℝ) : Function.Periodic (periodize f) 1 :=
  fun x => congrArg f (Int.fract_add_one x)

theorem periodize_contDiff {n : ℕ∞} {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hleft : ∀ x ≤ ε, f x = 0) (hright : ∀ x ≥ 1-ε, f x = 0) :
    ContDiff ℝ n (periodize f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let k := ⌊x⌋
  have hk : (k:ℝ) ≤ x ∧ x < (k:ℝ)+1 := Int.floor_eq_iff.mp rfl
  rcases hk.1.eq_or_lt with he | hi
  · apply (contDiff_const : ContDiff ℝ n (fun _ : ℝ => (0:ℝ))).contDiffAt.congr_of_eventuallyEq
    have H := Ioo_mem_nhds (show (k:ℝ)-ε < x by linarith) (show x < (k:ℝ)+ε by linarith)
    filter_upwards [H] with y hy
    have hya : (k:ℝ)-ε < y := hy.1
    have hyb : y < (k:ℝ)+ε := hy.2
    change f (Int.fract y) = 0
    by_cases hk' : (k:ℝ) ≤ y
    · have hky : ⌊y⌋=k := Int.floor_eq_iff.mpr ⟨hk',by linarith⟩
      apply hleft
      rw [Int.fract,hky]
      linarith
    · have hky : ⌊y⌋=k-1 := Int.floor_eq_iff.mpr (by
        push_cast
        constructor <;> linarith [lt_of_not_ge hk'])
      apply hright
      rw [Int.fract,hky]
      push_cast
      linarith
  · have hg : ContDiffAt ℝ n (fun y : ℝ => f (y-(k:ℝ))) x :=
      (hf.comp (contDiff_id.sub contDiff_const)).contDiffAt
    apply hg.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hi hk.2] with y hy
    change f (Int.fract y) = f (y-(k:ℝ))
    congr 1
    unfold Int.fract
    rw [Int.floor_eq_iff.mpr ⟨hy.1.le,hy.2⟩]

def interior (a b c d : ℝ) (x : ℝ) : ℝ :=
  Real.smoothTransition ((x-a)/(b-a)) * Real.smoothTransition ((d-x)/(d-c))

theorem interior_contDiff (a b c d : ℝ) {n : ℕ∞} : ContDiff ℝ n (interior a b c d) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem interior_zero {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hx : x ≤ a ∨ d ≤ x) : interior a b c d x = 0 := by
  rcases hx with h | h
  · rw [interior,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hab.le)),zero_mul]
  · rw [interior,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hcd.le)),mul_zero]

theorem interior_one {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hx : x ∈ Icc b c) : interior a b c d x = 1 := by
  rw [interior,Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by simpa using sub_le_sub_right hx.1 a)),
    Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr hcd)).mpr (by simpa using sub_le_sub_left hx.2 d)),one_mul]

theorem interior_bounds (a b c d x : ℝ) : interior a b c d x ∈ Icc (0:ℝ) 1 := by
  unfold interior
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

def extendChart (f : ℝ → ℝ) (a b c d : ℝ) : ℝ → ℝ :=
  periodize (fun x => interior a b c d x * f x)

theorem extendChart_contDiff {n : ℕ∞} {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hcd : c < d) (hd : d < 1) :
    ContDiff ℝ n (extendChart f a b c d) := by
  let ε := min (1/2:ℝ) (min a (1-d))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min ha (sub_pos.mpr hd))
  have hεa : ε ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hεd : ε ≤ 1-d := (min_le_right _ _).trans (min_le_right _ _)
  have hε' : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  apply periodize_contDiff ((interior_contDiff a b c d).mul hf) hε hε'
  · intro x hx
    rw [interior_zero hab hcd (.inl (hx.trans hεa)),zero_mul]
  · intro x hx
    rw [interior_zero hab hcd (.inr (by linarith only [hx,hεd])),zero_mul]

theorem extendChart_eq {f : ℝ → ℝ} {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hx : Int.fract x ∈ Icc b c) :
    extendChart f a b c d x = f (Int.fract x) := by
  rw [extendChart,periodize,interior_one hab hcd hx,one_mul]

end KAM.III.History.LoudPhase
