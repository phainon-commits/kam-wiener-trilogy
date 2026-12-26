import KAM.I.NewtonTube

/-! A pointwise quadratic error estimate for the analytic correction. -/
noncomputable section
namespace KAM.I.Newton
open Strip

variable {ρ σ ω W Y e : ℝ} {u w F : Strip.Seq} {φ : ℂ → ℂ}

theorem arithmetic_error (hs : 0 < σ) (hb : σ⁻¹ * W ≤ 1/2) :
    2 * (σ⁻¹ * W * e + 2 * 2 *
      ((σ⁻¹ * (σ⁻¹ * W) * (2*Y) + σ⁻¹ * Y) * (2*Y))) +
      2 * (σ⁻¹ * (2*Y) * (2*Y)) ≤ 2 * (σ⁻¹*W) * e + 40 * σ⁻¹ * Y^2 := by
  have h := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ 32 * σ⁻¹ * Y^2 by positivity)
  linarith

theorem within (hs : 0 < σ) {z : ℂ} (hz : z ∈ tube ρ) : |z.im| < ρ+σ :=
  lt_of_le_of_lt hz (lt_add_of_pos_right _ hs)

theorem strip_defect_bound (hs : 0 < σ)
    (hu : Mem (ρ+σ+σ) u) (hd : Mem (ρ+σ+σ) (D u)) (ha : size (ρ+σ+σ) (D u) ≤ 1)
    (hw : Mem (ρ+σ+σ) w) (hW : size (ρ+σ+σ) w ≤ W) (hb : σ⁻¹ * W ≤ 1/2)
    (hm : Mem (ρ+σ+σ) (translate ω w - w)) (hY : size (ρ+σ+σ) (translate ω w - w) ≤ Y)
    {x : ℂ} (hi : ∀ q, q = (0:ℂ) ∨ q = (ω:ℂ) ∨ q = -(ω:ℂ) →
      φ (x+q) ∈ tube ρ ∧ φ (x+q) - eval w (φ (x+q)) = x+q)
    (hf : Flux.balance (ω:ℂ) (eval (slope u)) (eval w) (φ x) =
      -Flux.defect (ω:ℂ) (eval F) (lift u) (φ x))
    (he : ‖Flux.defect (ω:ℂ) (eval F) (lift u) (φ x)‖ ≤ e) :
    ‖Flux.defect (ω:ℂ) (eval F) (lift u ∘ φ) x‖ ≤
      2 * (σ⁻¹*W) * e + 40 * σ⁻¹ * Y^2 := by
  have hdw := derivative_cost hw hs
  have hdu := derivative_cost hd hs
  rw [add_sub_cancel_right] at hdw hdu
  have hdd := derivative_cost hdw.1 hs
  rw [add_sub_cancel_right] at hdd
  have h₁ : ρ+σ ≤ ρ+σ+σ := by linarith
  have h₂ : ρ ≤ ρ+σ := by linarith
  have h₃ (z) (hz : z ∈ tube ρ) : |z.im| < ρ+σ+σ := (within hs hz).trans_le h₁
  have h₄ := hdw.2.trans (mul_le_mul_of_nonneg_left hW (by positivity))
  have h₅ := hdd.2.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
  have h₆ := hdu.2.trans (mul_le_of_le_one_right (by positivity) ha)
  have hd₁ (z) (hz : z ∈ tube ρ) :
      HasDerivAt (eval (slope u)) (eval (D (D u)) z) z := by
    have h := (mem_slope hd).hasDeriv (h₃ z hz)
    have heq : D (slope u) = D (D u) := by
      funext k
      by_cases hk : k = 0
      · simp [D,hk,mode]
      · simp [D,slope,unit,spike,hk]
    rw [show Coeff.diagonal mode (slope u) = _ from heq] at h
    exact h
  have h₇ (z) (hz : z ∈ tube ρ) : ‖eval (slope u) z‖ ≤ 2 := by
    have ht := ((unit_mem _).add hd).2
    rw [unit_size] at ht
    exact ((mem_slope hd).eval_bound (h₃ z hz).le).trans (ht.trans (by linarith))
  have hx := hi 0 (.inl rfl)
  rw [add_zero] at hx
  refine (local_defect (B := σ⁻¹ * W) (C := σ⁻¹ * (σ⁻¹ * W))
    (D := Y) (L := σ⁻¹ * Y) (N := σ⁻¹) (tube_convex ρ)
    (fun z hz => hw.hasDeriv (h₃ z hz))
    (fun z hz => hdw.1.hasDeriv (within hs hz))
    (fun z hz => deriv_lift hu hd (h₃ z hz)) hd₁
    (fun z hz => (hdw.1.eval_bound (within hs hz).le).trans h₄)
    (fun z hz => (hdd.1.eval_bound hz).trans h₅) hb h₇
    (fun z hz => (hdu.1.eval_bound (within hs hz).le).trans h₆)
    hx.1 hx.2 hf he ?_).trans (arithmetic_error hs hb)
  intro q hq
  have hq' : φ x + q ∈ tube ρ := by
    rcases hq with rfl|rfl
    · exact shift_tube hx.1 ω
    · rw [← Complex.ofReal_neg]
      exact shift_tube hx.1 (-ω)
  exact ⟨hq', (hi q (.inr hq)).1, (hi q (.inr hq)).2,
    eval_shift_diff hs (hw.restrict h₁).1 (hm.restrict h₁).1
      ((hm.restrict h₁).2.trans hY) hx.1 hq⟩

end KAM.I.Newton
