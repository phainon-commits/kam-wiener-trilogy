import KAM.III.SlowTailPrice
import KAM.III.FlowJetData

/-! Strip bounds for the exact logarithmic curvature of every positive slow prefix. -/
noncomputable section
namespace KAM.III.Slow
open KAM.I KAM.I.Strip KAM.II
open Wiener (X proj)

variable {ω p x V S t C : ℝ} {hw : Irrational ω} {f : X} {j K L : ℕ}

open Finset Filter
variable {ρ R : ℝ} {n : ℕ} {u : Strip.Seq}

open KAM.III.Moment KAM.III.Flow


def seriesB (u : Strip.Seq) := conv (D (D u)) (recip (D u))

structure Prefix (u : Strip.Seq) (ρ p : ℝ) : Prop where
  radius : 0 ≤ ρ
  real : RealSeq u
  small : Bound (weight ρ) (D u) (1/2)
  first : Bound (weight ρ) (D (D u)) (firstRate p)

theorem on_prefix (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ho : ‖f‖ ≤ 1)
    (hl : 0 < L) (hL : (L:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) :
    Prefix (slowLift ω L f) (width L) (h.P (j+1)) := by
  have he := Relative.prefix_solution reg hw hf hl
  have hm := he.deriv.restrict (by
    unfold width
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity) :
      width L ≤ (1/32:ℝ)/L)
  obtain ⟨hj,hb⟩ := slow_moment h reg j hf hL
    (by simpa using budget_two : budget ((2:ℕ):ℝ) 0.0484)
  have hc := constant_pos 2
  refine ⟨(Relative.width_pos hl).le,Relative.prefix_real ω f L,
    strip hm.1 (hm.2.trans (he.small.trans (by norm_num))),?_⟩
  exact strip hj (hb.trans (mul_le_of_le_one_right (by positivity) ho))

namespace Prefix

theorem cut (h : Prefix u ρ p) {σ : ℝ} (hs : 0 ≤ σ) (hl : σ ≤ ρ) : Prefix u σ p :=
  ⟨hs,h.real,h.small.restrict_strip hl,h.first.restrict_strip hl⟩

theorem series_bound (h : Prefix u ρ p) :
    Bound (weight ρ) (seriesB u) (firstRate p * 2) :=
  h.first.mul (h.small.reciprocal (strip_reg h.radius)) (strip_reg h.radius)

theorem eval_log (h : Prefix u ρ p) (x : ℝ) :
    (eval (seriesB u) x).re = logCurvature u x := by
  have hx : |(x:ℂ).im| ≤ ρ := by simpa using h.radius
  have hc := recip_eval h.small h.radius hx
  have hf := (unstrip (h.small.reciprocal (strip_reg h.radius))).1
  rw [seriesB,(unstrip h.first).1.eval_conv hf hx]
  have hu := h.real.differentiated
  have hi := recip_real h.small h.radius hu
  rw [← hu.eval_real,← hi.eval_real] at hc
  have he := congrArg Complex.re hc
  simp only [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_add,zero_mul,sub_zero] at he
  rw [← hi.eval_real,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    logCurvature,slopeDerivative,physicalSlope,div_eq_mul_inv]
  rw [← eq_inv_of_mul_eq_one_right he]

theorem log_diff {v : Strip.Seq} {a b : ℝ} (h : Prefix u ρ p) (g : Prefix v ρ p)
    (ha : Bound (weight ρ) (D u-D v) a) (hb : Bound (weight ρ) (D (D u)-D (D v)) b) :
    Bound (weight ρ) (seriesB u-seriesB v) (b*2+firstRate p*(4*a)) :=
  Bound.diff_prod h.radius h.first (h.small.reciprocal (strip_reg h.radius))
    g.first (g.small.reciprocal (strip_reg h.radius)) hb
    (Bound.diff_recip h.radius h.small g.small ha)

end Prefix
end KAM.III.Slow
