import KAM.III.MomentChain

/-! One extra derivative of the inverse edge coefficient. -/
noncomputable section
namespace KAM.III.Moment
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux


variable {W V : ℤ → ℝ} {f g : Strip.Seq} {a b c ρ σ R U : ℝ} {d : ℕ}

theorem reciprocal_rule (hr : 0 < ρ) (hf : Bound (weight ρ) f (1/2))
    (hD : Mem ρ (D f)) : D (recip f) = -conv (D f) (conv (recip f) (recip f)) := by
  have h₀ := (unstrip hf).1
  have hb := (unstrip (hf.reciprocal (strip_reg hr.le))).1
  have hc := (hb.product hb hr.le).1
  refine derivative_ext hr hb (hD.product hc hr.le).1.neg ?_
  intro x
  have hx : |(x:ℂ).im| < ρ := by simpa
  have h := (((h₀.hasDeriv hx).const_add 1).mul (hb.hasDeriv hx)).congr_of_eventuallyEq
    (f₁ := fun _ : ℂ => (1:ℂ))
    ((near_axis hr x).mono fun z hz => (recip_eval hf hr.le hz).symm)
  have he := h.unique (hasDerivAt_const (x:ℂ) (1:ℂ))
  have ha := recip_eval hf hr.le hx.le
  rw [eval_neg,hD.eval_conv hc hx.le,hb.eval_conv hb hx.le]
  have hi : eval (D (recip f)) x = -(eval (D f) x * (eval (recip f) x * eval (recip f) x)) := by
    linear_combination eval (recip f) x * he - eval (D (recip f)) x * ha
  rw [← hi]
  exact hb.hasDeriv hx

theorem Bound.recip_jet (hr : 0 < ρ) (hu : 0 < U)
    (hf : Control d U ρ f (1/2)) (hD : Control d U ρ (D f) a) :
    Control d U ρ (D (recip f)) (a*(2*2)) := by
  have hw : Regular (scaled d U ρ) := scaled_good hu hr.le
  have hb := hf.reciprocal hw
  rw [reciprocal_rule hr (hf.to_strip hu) (hD.plain hu).1]
  exact (hD.mul (hb.mul hb hw) hw).neg

theorem Bound.dual_jet (hr : 0 < ρ) (hu : 0 < U) (ω : ℝ)
    (hf : Control d U ρ f (1/2)) (hD : Control d U ρ (D f) a) :
    Control d U ρ (D (dual ω f)) (16*a) := by
  have hw : Regular (scaled d U ρ) := scaled_good hu hr.le
  have hb := hf.reciprocal hw
  have hc := Bound.recip_jet hr hu hf hD
  have hb' := hb.translate hw.pos ω
  have hc' : Control d U ρ (D (Strip.translate ω (recip f))) (a*(2*2)) := by
    rw [D_translate]; exact hc.translate hw.pos ω
  rw [dual,product_rule hr (hb.plain hu).1 (hb'.plain hu).1 (hc.plain hu).1 (hc'.plain hu).1]
  exact ((hc.mul hb' hw).add (hb.mul hc' hw) hw.pos).weaken (by linarith)

end KAM.III.Moment
