import KAM.I.NewtonData
import KAM.I.JetFourier

/-! The obstruction vanishes exactly even for complex lifts and forces. -/
noncomputable section
namespace KAM.I.Newton

open KAM.I.Strip MeasureTheory

def primitive (F : Strip.Seq) : Strip.Seq := Coeff.invertOffZero mode F

theorem mode_lower {k : ℤ} (hk : k ≠ 0) : 1 ≤ ‖mode k‖ := by
  rw [norm_mode]
  have h : (1:ℝ) ≤ |(k:ℝ)| := by
    have e : (1:ℤ) ≤ |k| := by have ha := abs_pos.mpr hk; omega
    exact_mod_cast e
  exact one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi]) h

theorem Force.primitive_deriv {F : Strip.Seq} (hf : Force F) (z : ℂ) :
    HasDerivAt (eval (primitive F)) (eval F z) z := by
  have hm : ∀ k ≠ 0, mode k ≠ 0 := fun k hk =>
    norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (mode_lower hk))
  have hb (k) (hk : k ≠ 0) : ‖mode k‖⁻¹ ≤ 1 * weight 0 k := by
    rw [weight_real, one_mul]
    exact inv_le_one_of_one_le₀ (mode_lower hk)
  have he := (hf.1 (|z.im|+1)).inverse_bound (m := mode) zero_le_one hm hb
  dsimp only at he
  rw [sub_zero] at he
  have eq : Coeff.removeMean F = F := by
    funext k
    by_cases h : k = 0
    · simp [Coeff.removeMean, h, hf.2]
    · simp [Coeff.removeMean, h]
  have ht := he.1.hasDeriv (z := z) (by linarith)
  rw [he.2.2.1, eq] at ht
  exact ht

def action (ω : ℝ) (F u : Strip.Seq) (z : ℂ) :=
  (lift u z - lift u (z-ω)) * (lift u z - lift u (z-ω)) / 2 +
    eval (primitive F) (lift u z)

def current (ω : ℝ) (u : Strip.Seq) :=
  conv (slope u) (spike 0 ω + (translate ω u - u))

variable {F u : Strip.Seq} {ρ : ℝ}

theorem action_periodic (ω : ℝ) (F u : Strip.Seq) (z : ℂ) :
    action ω F u (z+1) = action ω F u z := by
  unfold action
  rw [show z+1-ω = z-ω+1 by ring, degree, degree, add_sub_add_right_eq_sub, eval_periodic]

theorem mem_current (hp : 0 ≤ ρ) (hu : Mem ρ u) (hd : Mem ρ (D u)) (ω : ℝ) :
    Mem ρ (current ω u) :=
  ((mem_slope hd).product ((mem_spike ρ 0 ω).add
    ((hu.translate_bound ω).1.sub hu).1).1 hp).1

theorem eval_current (hu : Mem ρ u) (hd : Mem ρ (D u)) (ω : ℝ)
    {z : ℂ} (hz : |z.im| ≤ ρ) :
    eval (current ω u) z = eval (slope u) z * (lift u (z+ω) - lift u z) := by
  have ht := (hu.translate_bound ω).1
  have hs := mem_spike ρ 0 ω
  rw [current, (mem_slope hd).eval_conv (hs.add (ht.sub hu).1).1 hz,
    hs.eval_add (ht.sub hu).1 hz, ht.eval_sub hu hz, eval_const, eval_translate]
  unfold lift
  ring

def actionD (ω : ℝ) (F u : Strip.Seq) : Strip.Seq :=
  source ω F u + (current ω u - translate (-ω) (current ω u))

theorem action_deriv (hu : Mem ρ u) (hd : Mem ρ (D u)) (hf : Force F) (ω : ℝ)
    {z : ℂ} (hz : |z.im| < ρ) :
    HasDerivAt (action ω F u) (eval (actionD ω F u) z) z := by
  have hp := (abs_nonneg _).trans hz.le
  have hm : |(z-ω).im| < ρ := by simpa using hz
  have hh := deriv_lift hu hd hz
  have hm' : HasDerivAt (fun x : ℂ => lift u (x-ω)) (eval (slope u) (z-ω)) z := by
    have h := (deriv_lift hu hd hm).comp z ((hasDerivAt_id' z).sub_const (ω:ℂ))
    rw [mul_one] at h
    exact h
  have dq := hh.sub hm'
  have hq := mem_current hp hu hd ω
  have eq : eval (actionD ω F u) z =
      ((eval (slope u) z - eval (slope u) (z-ω)) * (lift u z - lift u (z-ω)) +
       (lift u z - lift u (z-ω)) * (eval (slope u) z - eval (slope u) (z-ω))) / 2 +
      eval F (lift u z) * eval (slope u) z := by
    have hn := (hq.translate_bound (-ω)).1
    rw [actionD, (mem_source hp hu hd hf ω).eval_add (hq.sub hn).1 hz.le,
      hq.eval_sub hn hz.le, eval_source hu hd hf ω hz.le,
      eval_translate, Complex.ofReal_neg, ← sub_eq_add_neg, eval_current hu hd ω hz.le,
      eval_current hu hd ω hm.le, sub_add_cancel]
    unfold Flux.defect
    ring
  rw [eq]
  exact ((dq.mul dq).div_const 2).add ((hf.primitive_deriv (lift u z)).comp z hh)

theorem source_mean_zero (hp : 0 < ρ) (hu : Mem ρ u) (hd : Mem ρ (D u))
    (hf : Force F) (ω : ℝ) : source ω F u 0 = 0 := by
  have hq := mem_current hp.le hu hd ω
  have hg := mem_source hp.le hu hd hf ω
  have hh : Mem ρ (actionD ω F u) := (hg.add (hq.sub (hq.translate_bound (-ω)).1).1).1
  have he := hh.integral_eval hp.le
  have h (x : ℝ) : HasDerivAt (fun t : ℝ => action ω F u t)
      (eval (actionD ω F u) x) x :=
    (action_deriv hu hd hf ω (z := (x:ℂ)) (by simpa using hp)).comp_ofReal
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((hh.continuous_eval hp.le).intervalIntegrable _ _)] at he
  have ht := action_periodic ω F u 0
  rw [zero_add] at ht
  simpa [ht, actionD, translate] using he.symm

end KAM.I.Newton
