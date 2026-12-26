import KAM.I.JacobiDerivative
import KAM.I.NewtonFlux
import KAM.I.JetFourier

/-! The homogeneous slope solution and a flux identity for a linearized solution. -/
noncomputable section
namespace KAM.I.Newton
open Strip Filter Topology

variable {ρ ω : ℝ} {F u v g : Strip.Seq}

theorem Solution.slope_equation (h : Solution ω ρ F u) (hr : 0 < ρ) (hf : Force F)
    (x : ℝ) : linearized ω F u (slope u) x = 0 := by
  have ht (t : ℝ) := deriv_lift h.mem h.deriv (z := t) (by simpa using hr)
  have h₁ := ht (x+ω)
  have h₂ := ht (x-ω)
  rw [Complex.ofReal_add] at h₁
  rw [Complex.ofReal_sub] at h₂
  have hd := (((h₁.comp (x:ℂ) ((hasDerivAt_id' (x:ℂ)).add_const (ω:ℂ))).add
    (h₂.comp (x:ℂ) ((hasDerivAt_id' (x:ℂ)).sub_const (ω:ℂ)))).sub ((ht x).const_mul 2)).sub
    (((hf.1 (|(lift u x).im|+1)).hasDeriv (z := lift u x) (by linarith)).comp _ (ht x))
  have he : Flux.defect (ω:ℂ) (eval F) (lift u) =ᶠ[𝓝 (x:ℂ)] fun _ => 0 := by
    have ho : IsOpen {y : ℂ | |y.im| < ρ} := isOpen_lt Complex.continuous_im.abs continuous_const
    filter_upwards [ho.mem_nhds (show (x:ℂ) ∈ {y : ℂ | |y.im| < ρ} by simpa using hr)]
      with y hy
    exact h.exact_eq y (le_of_lt hy)
  have hh := hd.unique ((hasDerivAt_const (x:ℂ) (0:ℂ)).congr_of_eventuallyEq he)
  simpa [linearized,D] using hh

theorem to_flux {b : Strip.Seq}
    (ha : Mem 0 (slope u)) (hb : Mem 0 b) (hi : conv (jacobi ω u) b = unit)
    (hv : Mem 0 v) (hg : Mem 0 g)
    (hs : ∀ x, linearized ω F u (slope u) x = 0)
    (he : ∀ x : ℝ, linearized ω F u v x = eval g x) :
    ∃ w, Mem 0 w ∧ conv (slope u) w = v ∧
      let p := conv (jacobi ω u) (translate ω w - w)
      p - translate (-ω) p = conv (slope u) g := by
  let a := slope u
  let w := conv (conv (translate ω a) b) v
  have ht := (ha.translate_bound ω).1
  have hA : Mem 0 (jacobi ω u) := (ha.product ht le_rfl).1
  have hw : Mem 0 w := ((ht.product hb le_rfl).1.product hv le_rfl).1
  have hx (x : ℝ) : |(x:ℂ).im| ≤ 0 := by simp
  have hw' (x : ℝ) : eval v x = eval (slope u) x * eval w x := by
    have h := hA.eval_conv hb (hx x)
    rw [hi,eval_unit,jacobi,ha.eval_conv ht (hx x)] at h
    dsimp [w,a]
    rw [(ht.product hb le_rfl).1.eval_conv hv (hx x),ht.eval_conv hb (hx x)]
    linear_combination eval v x * h
  refine ⟨w,hw,?_,?_⟩
  · apply (ha.product hw le_rfl).1.eval_ext hv le_rfl le_rfl
    intro x
    rw [ha.eval_conv hw (hx x),hw']
  intro p
  have hp := (hA.product ((hw.translate_bound ω).1.sub hw).1 le_rfl).1
  apply (hp.sub (hp.translate_bound (-ω)).1).1.eval_ext
    (ha.product hg le_rfl).1 le_rfl le_rfl
  intro x
  have hh := flux_value (ω := ω) le_rfl ha hw (hx x)
  refine hh.trans ?_
  rw [ha.eval_conv hg (hx x)]
  apply congrArg (eval (slope u) x * ·)
  have hl := he x
  have h₀ := hs x
  unfold linearized at hl h₀
  rw [hw',hw',hw'] at hl
  simp only [Complex.ofReal_add,Complex.ofReal_sub] at hl h₀
  unfold Flux.balance
  linear_combination hl - eval w x * h₀

end KAM.I.Newton
