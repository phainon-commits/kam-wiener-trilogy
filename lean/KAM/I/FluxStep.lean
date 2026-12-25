import KAM.I.FluxBound
import KAM.I.LiftInverse

/-! Real inverse update with a moving parameter origin. -/
namespace KAM.I.Flux

theorem center_cost {H h : ℝ → ℝ} {D : ℝ}
    (hH : Continuous H) (hc : Continuous h)
    (hm : (∫ x in (0:ℝ)..1, h x - x) = 0)
    (hl : ∀ x y, ‖h x - h y‖ ≤ 2 * ‖x-y‖) (hd : ∀ x, ‖H x - h x‖ ≤ D) :
    let m := ∫ x in (0:ℝ)..1, H x - x
    ∀ x, ‖H (x-m) - h x‖ ≤ 3 * D := by
  intro m x
  have h₀ : Continuous (fun x => H x - x) := hH.sub continuous_id
  have h₁ : Continuous (fun x => h x - x) := hc.sub continuous_id
  have h₂ := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (C := D) (f := fun x => H x - x - (h x - x))
    (fun x _ => by simpa using hd x)
  rw [intervalIntegral.integral_sub (h₀.intervalIntegrable _ _) (h₁.intervalIntegrable _ _),
    hm, sub_zero] at h₂
  have hm' : ‖m‖ ≤ D := by simpa [m] using h₂
  have hb := hl (x-m) x
  rw [show x-m-x = -m by ring, norm_neg] at hb
  have ht := norm_add_le (H (x-m) - h (x-m)) (h (x-m) - h x)
  rw [sub_add_sub_cancel] at ht
  linarith [hd (x-m)]

/-- A real update conditional on the Taylor controls and the cohomological solve. -/
theorem real_step {ω B M e U V W : ℝ} {F h w a b : ℝ → ℝ}
    (hc : Continuous h) (hd : ∀ x, h (x+1) = h x + 1)
    (hm : (∫ x in (0:ℝ)..1, h x - x) = 0) (hl : ∀ x y, ‖h x - h y‖ ≤ 2 * ‖x-y‖)
    (wc : Continuous w) (wp : Function.Periodic w 1)
    (wl : ∀ x y, |w x - w y| ≤ |x-y| / 2) (ww : ∀ x, ‖w x‖ ≤ W)
    (hf : ∀ y, balance ω a w y = -defect ω F h y)
    (hb : ∀ x, ‖b x‖ ≤ B) (hB : B ≤ 1/2) (ha : ∀ x, ‖a x‖ ≤ M)
    (he : ∀ x, ‖defect ω F h x‖ ≤ e)
    (ht : ∀ y s d, s = ω ∨ s = -ω → ‖d‖ ≤ 2 * ‖w (y+s) - w y‖ →
      ‖rem w (y+s) d (b y)‖ ≤ U ∧ ‖rem h (y+s) d (a (y+s))‖ ≤ V) :
    ∃ H : ℝ → ℝ, Continuous H ∧ (∀ x, H (x+1) = H x + 1) ∧
      (∫ x in (0:ℝ)..1, H x - x) = 0 ∧ (∀ x, ‖H x - h x‖ ≤ 6 * W) ∧
      ∀ x, ‖defect ω F H x‖ ≤ 2 * (B * e + 2 * M * U) + 2 * V := by
  obtain ⟨φ, hi, hφ, _⟩ := inverse_change wc wp wl
  let G := h ∘ φ
  have gc : Continuous G := hc.comp φ.continuous
  have gd (x) : G (x+1) = G x + 1 := by simp only [G, Function.comp_apply, hφ, hd]
  have gi (x) : ‖G x - h x‖ ≤ 2 * W := by
    have he' := hl (φ x) x
    rw [show φ x - x = w (φ x) by linarith [hi x]] at he'
    exact he'.trans (mul_le_mul_of_nonneg_left (ww _) (by norm_num))
  let m := ∫ x in (0:ℝ)..1, G x - x
  refine ⟨fun x => G (x-m), gc.comp (continuous_id.sub continuous_const), ?_,
    center_lift gc gd, ?_, ?_⟩
  · intro x
    change G (x+1-m) = G (x-m) + 1
    rw [show x+1-m = x-m+1 by ring, gd]
  · intro x
    exact (center_cost gc hc hm hl gi x).trans_eq (by ring)
  intro x
  have hx : defect ω F (fun z => G (z-m)) x = defect ω F G (x-m) := by
    dsimp only [defect]
    rw [show x+ω-m = x-m+ω by ring, show x-ω-m = x-m-ω by ring]
  rw [hx]
  let y := φ (x-m)
  have wl' : ∀ x z, ‖w x - w z‖ ≤ ‖x-z‖ / 2 := wl
  have hp := ht y ω _ (.inl rfl) (delta_bound hi (x-m) ω wl')
  have hn := ht y (-ω) _ (.inr rfl) (delta_bound hi (x-m) (-ω) wl')
  simp only [← sub_eq_add_neg] at hn
  exact defect_bound (cancellation hi hf (x-m) (b y)) (hb _) hB (he _) (ha _) (ha _)
    hp.1 hn.1 hp.2 hn.2

end KAM.I.Flux
