import KAM.III.MomentReciprocal
import KAM.III.FlowAlgebra

/-! Stable inversion and product estimates on a common strip. -/
noncomputable section
namespace KAM.III.Moment
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux


variable {W V : ℤ → ℝ} {f g : Strip.Seq} {a b c ρ σ R U : ℝ} {d : ℕ}

theorem Bound.restrict_strip (h : Bound (weight ρ) f a) (hs : σ ≤ ρ) :
    Bound (weight σ) f a := h.mono (weight_pos _) (weight_mono hs)

theorem Bound.diff_prod {x y : Strip.Seq} {u v : ℝ} (hr : 0 ≤ ρ)
    (hf : Bound (weight ρ) f a) (hg : Bound (weight ρ) g b)
    (hx : Bound (weight ρ) x a) (hy : Bound (weight ρ) y b)
    (hu : Bound (weight ρ) (f-x) u) (hv : Bound (weight ρ) (g-y) v) :
    Bound (weight ρ) (conv f g - conv x y) (u*b + a*v) := by
  have hn := weight_pos ρ
  refine strip (unstrip ((hf.mul hg (strip_reg hr)).sub (hx.mul hy (strip_reg hr)) hn)).1 ?_
  exact (Flow.size_diff_prod hr (unstrip hf).1 (unstrip hg).1 (unstrip hx).1 (unstrip hy).1).trans
    (add_le_add (mul_le_mul (unstrip hu).2 (unstrip hg).2 (size_nonneg ..) (hu.nn hn))
      (mul_le_mul (unstrip hx).2 (unstrip hv).2 (size_nonneg ..) (hx.nn hn)))

theorem Bound.diff_recip (hr : 0 ≤ ρ) (hf : Bound (weight ρ) f (1/2))
    (hg : Bound (weight ρ) g (1/2)) (hd : Bound (weight ρ) (f-g) a) :
    Bound (weight ρ) (recip f - recip g) (4*a) := by
  have hw := strip_reg hr
  have hx := hf.reciprocal hw
  have hy := hg.reciprocal hw
  have hz := hx.mul hy hw
  have hu := hd.neg.mul hz hw
  have e : recip f - recip g = conv (-(f-g)) (conv (recip f) (recip g)) := by
    apply (unstrip (hx.sub hy hw.pos)).1.eval_ext (unstrip hu).1 hr hr
    intro t
    have ht : |(t:ℂ).im| ≤ ρ := by simpa
    rw [(unstrip hx).1.eval_sub (unstrip hy).1 ht,(unstrip hd.neg).1.eval_conv (unstrip hz).1 ht,
      (unstrip hx).1.eval_conv (unstrip hy).1 ht,eval_neg,(unstrip hf).1.eval_sub (unstrip hg).1 ht]
    linear_combination eval (recip g) t * recip_eval hf hr ht - eval (recip f) t * recip_eval hg hr ht
  rw [e]
  exact hu.weaken (by linarith)

def dual (ω : ℝ) (f : Strip.Seq) := conv (recip f) (Strip.translate ω (recip f))

theorem Bound.dual_est (hw : Regular W) (ω : ℝ) (hf : Bound W f (1/2)) :
    Bound W (dual ω f) 4 := by
  have hx := hf.reciprocal hw
  exact (hx.mul (hx.translate hw.pos ω) hw).weaken (by norm_num)

theorem Bound.diff_dual (hr : 0 ≤ ρ) (ω : ℝ) (hf : Bound (weight ρ) f (1/2))
    (hg : Bound (weight ρ) g (1/2)) (hd : Bound (weight ρ) (f-g) a) :
    Bound (weight ρ) (dual ω f - dual ω g) (16*a) := by
  have hx := hf.reciprocal (strip_reg hr)
  have hy := hg.reciprocal (strip_reg hr)
  have hu := Bound.diff_recip hr hf hg hd
  have he : Strip.translate ω (recip f) - Strip.translate ω (recip g) = Strip.translate ω (recip f - recip g) := by
    funext k
    simp [Strip.translate,mul_sub]
  have hv : Bound (weight ρ) (Strip.translate ω (recip f) - Strip.translate ω (recip g)) (4*a) :=
    he.symm ▸ hu.translate (weight_pos _) ω
  exact (Bound.diff_prod hr hx (hx.translate (weight_pos _) ω) hy
    (hy.translate (weight_pos _) ω) hu hv).weaken (by linarith)

end KAM.III.Moment
