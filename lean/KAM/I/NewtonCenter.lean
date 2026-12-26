import KAM.I.NewtonData
import KAM.I.JetFourier

/-! Recentring a complex inverse update by a translation of its argument. -/
noncomputable section
namespace KAM.I.Newton
open Strip

def shift (c : ℂ) (f : Strip.Seq) (k : ℤ) := wave k c * f k

theorem shift_eval (c : ℂ) (f : Strip.Seq) (z : ℂ) :
    eval (shift c f) z = eval f (z+c) := by
  apply tsum_congr
  intro k
  rw [shift, wave_translate]
  ring

variable {ρ σ : ℝ} {u f : Strip.Seq}

theorem shift_cost (hu : Mem (ρ+σ) u) {c : ℂ} (hc : ‖c‖ ≤ σ) :
    Mem ρ (shift c u) ∧ size ρ (shift c u) ≤ size (ρ+σ) u := by
  have h (k : ℤ) : ‖wave k c‖ ≤ 1 * weight σ k := by
    rw [one_mul]
    exact wave_norm ((Complex.abs_im_le_norm c).trans hc) k
  have he := hu.multiplier (m := fun k => wave k c) h
  rw [add_sub_cancel_right, one_mul] at he
  exact he

theorem compose_zero (hp : 0 ≤ ρ) (hu : Mem ρ u) : compose u 0 = u := by
  have h₀ := mem_zero ρ
  have hm : Mem (ρ + size ρ 0) u := by rw [size_zero, add_zero]; exact hu
  apply (compose_bound h₀ hp hm).1.eval_ext hu hp hp
  intro x
  rw [eval_compose h₀ hm (by simpa using hp)]
  simp [eval]

theorem shift_eq_compose (hp : 0 ≤ ρ) (hu : Mem (ρ+σ) u) {c : ℂ} (hc : ‖c‖ ≤ σ) :
    shift c u = compose u (spike 0 c) := by
  have hh : size ρ (spike 0 c) ≤ σ := by simpa [size_spike] using hc
  have hm := mem_spike ρ 0 c
  apply (shift_cost hu hc).1.eval_ext (compose_on_ball hp hu hm hh).1 hp hp
  intro x
  rw [shift_eval, eval_compose hm (hu.restrict (add_le_add_right hh ρ)).1
    (by simpa using hp), eval_const]

theorem displacement (hp : 0 ≤ ρ) (hu : Mem (ρ+σ) u) (hd : Mem (ρ+σ) (D u))
    (hb : size (ρ+σ) (D u) ≤ 1) (hf : Mem ρ f) (hs : size ρ f ≤ σ) :
    size ρ (compose u f - u) ≤ size ρ f := by
  have h₀ := (size_nonneg _ _).trans hs
  have ht := compose_diff hf (mem_zero _) hp hs
    (by rw [size_zero]; exact h₀) hu hd
  rw [compose_zero hp (hu.restrict (le_add_of_nonneg_right h₀)).1, sub_zero] at ht
  exact ht.trans (mul_le_of_le_one_left (size_nonneg _ _) hb)

def recenter (f : Strip.Seq) := shift (-f 0) f - spike 0 (f 0)

theorem recenter_zero (f : Strip.Seq) : recenter f 0 = 0 := by
  simp [recenter, shift, spike]

theorem recenter_eval (hf : Mem (ρ+σ) f) (hb : ‖f 0‖ ≤ σ)
    (z : ℂ) (hz : |z.im| ≤ ρ) :
    lift (recenter f) z = lift f (z-f 0) := by
  have hs := (shift_cost hf (c := -f 0) (by simpa using hb)).1
  rw [lift, lift, recenter, hs.eval_sub (mem_spike _ _ _) hz, shift_eval, eval_const]
  ring

theorem recenter_cost (hp : 0 ≤ ρ) (hu : Mem (ρ+σ) u) (hd : Mem (ρ+σ) (D u))
    (hb : size (ρ+σ) (D u) ≤ 1) (hz : u 0 = 0)
    (hf : Mem (ρ+σ) f) (hs : size (ρ+σ) (f-u) ≤ σ) :
    Mem ρ (recenter f) ∧ size ρ (recenter f - u) ≤ 3 * size (ρ+σ) (f-u) ∧
    ‖f 0‖ ≤ size (ρ+σ) (f-u) := by
  have hm := (hf.sub hu).1
  have he := hm.mean_bound
  rw [Pi.sub_apply, hz, sub_zero] at he
  have hc : ‖-f 0‖ ≤ σ := by rw [norm_neg]; exact he.trans hs
  have hx := shift_cost hm hc
  have ht := shift_cost hf hc
  have hv := shift_cost hu hc
  have hy := mem_spike ρ 0 (-f 0)
  have hy' : size ρ (spike 0 (-f 0)) = ‖f 0‖ := by simp [size_spike]
  have hs' : size ρ (shift (-f 0) u - u) ≤ ‖f 0‖ := by
    rw [shift_eq_compose hp hu hc, ← hy']
    exact displacement hp hu hd hb hy (hy'.trans_le (he.trans hs))
  have hm' := (hv.1.sub (hu.restrict (le_add_of_nonneg_right ((norm_nonneg _).trans hc))).1).1
  have eq : recenter f - u =
      (shift (-f 0) (f-u) + (shift (-f 0) u - u)) - spike 0 (f 0) := by
    funext k
    simp only [recenter, shift, Pi.sub_apply, Pi.add_apply]
    ring
  have hs₀ := mem_spike ρ 0 (f 0)
  have h₁ := hx.1.add hm'
  have h₂ := h₁.1.sub hs₀
  refine ⟨(ht.1.sub hs₀).1, ?_, he⟩
  rw [eq]
  refine h₂.2.trans ?_
  rw [size_spike, weight_zero, one_mul]
  linarith [h₁.2, hx.2]

end KAM.I.Newton
