import KAM.III.MomentJets
import KAM.III.MomentDistance

/-! Exact chain and product rules in the common strip with no loss of derivative weights. -/
noncomputable section
namespace KAM.III.Moment
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux


variable {W V : ℤ → ℝ} {f g : Strip.Seq} {a b c ρ σ R U : ℝ} {d : ℕ}

open Filter Topology

theorem derivative_ext (hr : 0 < ρ) (hf : Mem ρ f) (hg : Mem ρ g)
    (he : ∀ x : ℝ, HasDerivAt (eval f) (eval g x) (x:ℂ)) : D f = g := by
  apply (hf.derivative (half_pos hr)).1.eval_ext hg (by linarith) hr.le
  intro x
  exact (hf.hasDeriv (by simpa using hr : |(x:ℂ).im| < ρ)).unique (he x)

theorem near_axis (hr : 0 < ρ) (x : ℝ) : ∀ᶠ w : ℂ in 𝓝 (x:ℂ), |w.im| ≤ ρ :=
  (Complex.continuous_im.abs.continuousAt.eventually
    (gt_mem_nhds (by simpa using hr : |(x:ℂ).im| < ρ))).mono fun _ h => le_of_lt h

theorem product_rule (hr : 0 < ρ) (hf : Mem ρ f) (hg : Mem ρ g)
    (h₁ : Mem ρ (D f)) (h₂ : Mem ρ (D g)) :
    D (conv f g) = conv (D f) g + conv f (D g) := by
  have h₃ := (h₁.product hg hr.le).1
  have h₄ := (hf.product h₂ hr.le).1
  refine derivative_ext hr (hf.product hg hr.le).1 (h₃.add h₄).1 ?_
  intro x
  have hx : |(x:ℂ).im| < ρ := by simpa
  rw [h₃.eval_add h₄ hx.le,h₁.eval_conv hg hx.le,hf.eval_conv h₂ hx.le]
  refine ((hf.hasDeriv hx).mul (hg.hasDeriv hx)).congr_of_eventuallyEq ?_
  exact (near_axis hr x).mono fun _ hz => hf.eval_conv hg hz

theorem chain_rule (hr : 0 < ρ) (hu : Mem ρ g) (hd : Mem ρ (D g))
    (hf : Mem (ρ+size ρ g) f) (hD : Mem (ρ+size ρ g) (D f)) :
    D (compose f g) = conv (compose (D f) g) (Newton.slope g) := by
  have h₁ := (compose_on_ball hr.le hf hu le_rfl).1
  have h₂ := (compose_on_ball hr.le hD hu le_rfl).1
  have h₃ := Newton.mem_slope hd
  refine derivative_ext hr h₁ (h₂.product h₃ hr.le).1 ?_
  intro x
  have hx : |(x:ℂ).im| < ρ := by simpa
  have he : |(Newton.lift g x).im| < ρ + size ρ g :=
    (abs_add_le (x:ℂ).im (eval g x).im).trans_lt
      (add_lt_add_of_lt_of_le hx ((Complex.abs_im_le_norm _).trans (hu.eval_bound hx.le)))
  rw [h₂.eval_conv h₃ hx.le,eval_compose hu hD hx.le]
  refine ((hf.hasDeriv he).comp (x:ℂ) (Newton.deriv_lift hu hd hx)).congr_of_eventuallyEq ?_
  exact (near_axis hr x).mono fun _ hz => eval_compose hu hf hz

end KAM.III.Moment
