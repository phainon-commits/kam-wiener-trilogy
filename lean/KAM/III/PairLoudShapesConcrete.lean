import KAM.III.PairLoudShapes

noncomputable section
namespace KAM.III.History.LoudPhase
open Set

/-- These coordinate profiles agree with the original polynomials on the
open region carrying all switches. -/
def chartPower (e : ℕ) : ℝ → ℝ :=
  extendChart (fun x => x^e) (0.1:ℝ) 0.19 0.71 0.8

def chartMask : ℝ → ℝ :=
  periodize (interior (0.2:ℝ) 0.31 0.59 0.7)

def fastMask : ℝ → ℝ :=
  periodize (interior (0.3:ℝ) 0.4 0.55 0.65)

def fastExtensionMask : ℝ → ℝ :=
  periodize (interior (0.1:ℝ) 0.2 0.75 0.9)

def smoothShapes : Shapes where
  coord := chartPower 1
  square := chartPower 2
  cube := chartPower 3
  fastCoordinate := chartPower 1
  maskD := chartMask
  maskB := chartMask
  maskY := chartMask
  maskFast := fastMask
  fastCut := fastExtensionMask
  perCoord := by unfold chartPower extendChart; exact periodize_periodic _
  perSquare := by unfold chartPower extendChart; exact periodize_periodic _
  perCube := by unfold chartPower extendChart; exact periodize_periodic _
  perFastCoordinate := by unfold chartPower extendChart; exact periodize_periodic _
  perD := periodize_periodic _
  perB := periodize_periodic _
  perY := periodize_periodic _
  perFast := periodize_periodic _
  perCut := periodize_periodic _

theorem chartPower_contDiff (e : ℕ) {n : ℕ∞} : ContDiff ℝ n (chartPower e) :=
  extendChart_contDiff (contDiff_id.pow e) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem chartPower_exact (e : ℕ) {x : ℝ} (hx : Int.fract x ∈ Icc (0.19:ℝ) 0.71) :
    chartPower e x = Int.fract x^e :=
  extendChart_eq (by norm_num) (by norm_num) hx

theorem periodizedMask_contDiff {a b c d : ℝ} {n : ℕ∞} (ha : 0 < a)
    (hab : a < b) (hcd : c < d) (hd : d < 1) : ContDiff ℝ n (periodize (interior a b c d)) := by
  let ε := min (1/2:ℝ) (min a (1-d))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min ha (sub_pos.mpr hd))
  have hεa : ε ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hεd : ε ≤ 1-d := (min_le_right _ _).trans (min_le_right _ _)
  have hε' : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine periodize_contDiff (interior_contDiff a b c d) hε hε' (fun x hx => ?_) (fun x hx => ?_)
  · exact interior_zero hab hcd (.inl (hx.trans hεa))
  · exact interior_zero hab hcd (.inr (by linarith only [hx,hεd]))

theorem chartMask_contDiff {n : ℕ∞} : ContDiff ℝ n chartMask :=
  periodizedMask_contDiff (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem fastMask_contDiff {n : ℕ∞} : ContDiff ℝ n fastMask :=
  periodizedMask_contDiff (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem fastExtensionMask_contDiff {n : ℕ∞} : ContDiff ℝ n fastExtensionMask :=
  periodizedMask_contDiff (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem fastExtensionMask_one {x : ℝ} (hx : Int.fract x ∈ Icc (0.2:ℝ) 0.75) :
    fastExtensionMask x = 1 := interior_one (by norm_num) (by norm_num) hx

theorem fastMask_inside {x : ℝ} (hx : fastMask x ≠ 0) :
    Int.fract x ∈ Ioo (0.3:ℝ) 0.65 := by
  constructor
  · by_contra! hn
    exact hx (interior_zero (by norm_num : (0.3:ℝ)<0.4) (by norm_num : (0.55:ℝ)<0.65) (.inl hn))
  · by_contra! hn
    exact hx (interior_zero (by norm_num : (0.3:ℝ)<0.4) (by norm_num : (0.55:ℝ)<0.65) (.inr hn))

theorem fastMask_extension_interior {x y : ℝ} (hx : fastMask x ≠ 0)
    (hxy : |Int.fract x-Int.fract y| ≤ 0.05) : fastExtensionMask y = 1 := by
  have hm := fastMask_inside hx
  have he := abs_le.mp hxy
  exact fastExtensionMask_one ⟨by linarith only [hm.1,he.2],by linarith only [hm.2,he.1]⟩

end KAM.III.History.LoudPhase
