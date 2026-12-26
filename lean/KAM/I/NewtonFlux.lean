import KAM.I.NewtonMean
import KAM.I.StripFlux

/-! Actual pointwise cancellation on every interior horizontal line. -/
noncomputable section
namespace KAM.I.Newton
open Strip

variable {ρ σ τ γ ω : ℝ} {F u w : Strip.Seq}

theorem flux_value (hp : 0 ≤ ρ) (ha : Mem ρ (slope u)) (hw : Mem ρ w)
    {z : ℂ} (hz : |z.im| ≤ ρ) :
    let a := slope u
    let A := conv a (translate ω a)
    let p := conv A (translate ω w - w)
    eval (p - translate (-ω) p) z =
      eval a z * Flux.balance (ω : ℂ) (eval a) (eval w) z := by
  intro a A p
  have h₁ := (ha.translate_bound ω).1
  have h₂ := (hw.translate_bound ω).1
  have hA := (ha.product h₁ hp).1
  have hd := (h₂.sub hw).1
  have hP := (hA.product hd hp).1
  have hm : |(z-ω).im| ≤ ρ := by simpa using hz
  have he (x : ℂ) (hx : |x.im| ≤ ρ) :
      eval p x = eval a x * eval a (x+ω) * (eval w (x+ω) - eval w x) := by
    exact (hA.eval_conv hd hx).trans
      (by rw [ha.eval_conv h₁ hx, h₂.eval_sub hw hx, eval_translate, eval_translate])
  rw [hP.eval_sub (hP.translate_bound (-ω)).1 hz, eval_translate,
    Complex.ofReal_neg, ← sub_eq_add_neg, he z hz, he _ hm, sub_add_cancel]
  unfold Flux.balance
  ring

def jacobi (ω : ℝ) (u : Strip.Seq) := conv (slope u) (translate ω (slope u))

def correctionWave (ω : ℝ) (F u b : Strip.Seq) :=
  solvePlus ω (adjusted b (solveMinus ω (source ω F u)))

def FluxData (ω R : ℝ) (F u w : Strip.Seq) : Prop :=
  ∃ b, Mem R b ∧ size R b ≤ 2 ∧ conv (jacobi ω u) b = unit ∧
    1/2 ≤ ‖b 0‖ ∧ w = correctionWave ω F u b

theorem solve_balance (hp : 0 ≤ ρ) (hs : 0 < σ) (hτ : 0 ≤ τ) (hg : 0 < γ)
    (hd : dioph ω τ γ) (hF : Force F)
    (hu : Mem (ρ+σ+σ) u) (hm : Mem (ρ+σ+σ) (D u)) (hb : size (ρ+σ+σ) (D u) ≤ 1/16) :
    let g := source ω F u
    let K := rate τ σ / γ
    ∃ w, Mem ρ w ∧ size ρ w ≤ 10 * K * size (ρ+σ) (solveMinus ω g) ∧
      Mem (ρ+σ) (translate ω w - w) ∧
      size (ρ+σ) (translate ω w - w) ≤ 10 * size (ρ+σ) (solveMinus ω g) ∧
      w = solvePlus ω (translate ω w - w) ∧ FluxData ω (ρ+σ) F u w ∧
      ∀ z : ℂ, |z.im| ≤ ρ →
        Flux.balance (ω:ℂ) (eval (slope u)) (eval w) z =
          -Flux.defect (ω:ℂ) (eval F) (lift u) z := by
  intro g K
  have hρ : 0 < ρ+σ+σ := by linarith
  have hj : ρ+σ ≤ ρ+σ+σ := by linarith
  have hs' := hm.restrict hj
  obtain ⟨hA, b, h₁,h₂,h₃,h₄⟩ := slope_reciprocal (ω := ω) (add_nonneg hp hs.le)
    hs'.1 (hs'.2.trans hb)
  have hgm := mem_source hρ.le hu hm hF ω
  have hz := source_mean_zero hρ hu hm hF ω
  obtain ⟨v,hv,hv',hy,hy',he,hform,hq⟩ := flux_solve hp hs hτ hg hd hA h₁ h₃ h₂ h₄ hgm hz
  refine ⟨v,hv,hv',hy,hy',he,⟨b,h₁,h₂,h₃,h₄,hform⟩,?_⟩
  intro z hZ
  have hz' : |z.im| ≤ ρ+σ+σ := by linarith
  have ha := mem_slope (hm.restrict (by linarith : ρ ≤ ρ+σ+σ)).1
  have hn : eval (slope u) z ≠ 0 := by
    rw [eval_slope hm hz']
    intro h
    have hh := (hm.eval_bound hz').trans hb
    rw [show eval (D u) z = -1 by linear_combination h, norm_neg, norm_one] at hh
    norm_num at hh
  apply mul_left_cancel₀ hn
  have h := flux_value (ω := ω) hp ha hv hZ
  dsimp only at h hq
  unfold slope at h
  unfold slope
  rw [hq, eval_source hu hm hF ω hz', ← mul_neg] at h
  exact h.symm

end KAM.I.Newton
