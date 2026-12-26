import KAM.I.StripFixed
import KAM.I.StripDifference

/-! Reciprocals and the obstruction in the second difference equation. -/
noncomputable section
namespace KAM.I.Strip

def unit : Seq := spike 0 1

@[simp] theorem unit_at_zero : unit 0 = 1 := by simp [unit, spike]

theorem unit_mem (ρ : ℝ) : Mem ρ unit := summable_spike _ _ _

@[simp] theorem unit_size (ρ : ℝ) : size ρ unit = 1 := by
  change (∑' k, weight ρ k * ‖spike 0 1 k‖) = _
  rw [sum_spike, weight_zero, norm_one, one_mul]

theorem size_neg (ρ : ℝ) (f : Seq) : size ρ (-f) = size ρ f := by
  unfold size mass
  simp

theorem Mem.mean_bound {ρ : ℝ} {f : Seq} (hf : Mem ρ f) : ‖f 0‖ ≤ size ρ f := by
  simpa [mass] using hf.coeff 0

variable {ρ : ℝ} {f : Seq}

theorem reciprocal (hp : 0 ≤ ρ) (hf : Mem ρ f) (hb : size ρ f ≤ 1/2) :
    ∃ b, Mem ρ b ∧ size ρ b ≤ 2 ∧ conv (unit+f) b = unit ∧
      size ρ (b-unit) ≤ 2 * size ρ f ∧ 1 - 2 * size ρ f ≤ ‖b 0‖ := by
  let T := fun x => unit - conv f x
  have hm (x) (hx : Mem ρ x) (h : size ρ x ≤ 2) :
      Mem ρ (T x) ∧ size ρ (T x) ≤ 2 := by
    have ht := hf.product hx hp
    have hs := (unit_mem ρ).sub ht.1
    refine ⟨hs.1, hs.2.trans ?_⟩
    rw [unit_size]
    linarith [ht.2, mul_le_mul hb h (size_nonneg _ _) (by norm_num)]
  have hl (x y) (hx : Mem ρ x) (hy : Mem ρ y) :
      size ρ (T x - T y) ≤ 1/2 * size ρ (x-y) := by
    have he : T x - T y = -conv (x-y) f := by
      unfold T
      rw [hx.sub_conv hy hf hp, conv_comm x, conv_comm y, sub_sub_sub_cancel_left, neg_sub]
    rw [he, size_neg]
    refine ((hx.sub hy).1.product hf hp).2.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hb (size_nonneg _ _)
  obtain ⟨b, h₁, h₂, he⟩ := fixed_point (by norm_num) T hm (fun x y hx hy _ _ => hl x y hx hy)
  change unit - conv f b = b at he
  have he' : b - unit = -conv f b := by
    calc
      _ = (unit - conv f b) - unit := congrArg (fun z => z - unit) he.symm
      _ = _ := by rw [sub_right_comm, sub_self, zero_sub]
  have hc : size ρ (b-unit) ≤ 2 * size ρ f := by
    rw [he', size_neg, mul_comm]
    exact (hf.product h₁ hp).2.trans (mul_le_mul_of_nonneg_left h₂ (size_nonneg _ _))
  refine ⟨b, h₁, h₂, ?_, hc, ?_⟩
  · rw [add_conv (weight_pos _) (weight_add hp) (unit_mem ρ).summable hf.summable h₁.summable,
      unit, unit_conv]
    exact (sub_eq_iff_eq_add.mp he).symm
  have hh := ((h₁.sub (unit_mem _)).1.mean_bound).trans hc
  rw [Pi.sub_apply, unit_at_zero, norm_sub_rev] at hh
  linarith [norm_sub_norm_le (1:ℂ) (b 0), norm_one (α := ℂ)]

variable {b z A : Seq}

def adjusted (b z : Seq) : Seq := conv b z + (-(conv b z) 0 / b 0) • b

theorem obstruction (hp : 0 ≤ ρ) (hA : Mem ρ A) (hb : Mem ρ b)
    (hi : conv A b = unit) (h₁ : size ρ b ≤ 2) (h₂ : 1/2 ≤ ‖b 0‖)
    (hz : Mem ρ z) :
    ∃ (y : Seq) (c : ℂ), Mem ρ y ∧ size ρ y ≤ 10 * size ρ z ∧
      y = adjusted b z ∧ y 0 = 0 ∧ conv A y = z + c • unit := by
  let p := conv b z
  let c := -p 0 / b 0
  have hn : 0 < ‖b 0‖ := by linarith
  obtain ⟨hpm, hpb⟩ := hb.product hz hp
  have hps : size ρ p ≤ 2 * size ρ z :=
    hpb.trans (mul_le_mul_of_nonneg_right h₁ (size_nonneg _ _))
  have hc : ‖c‖ ≤ 4 * size ρ z := by
    rw [show c = -p 0 / b 0 by rfl, norm_div, norm_neg, div_le_iff₀ hn]
    have he := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 4 * size ρ z by
      exact mul_nonneg (by norm_num) (size_nonneg _ _))
    exact (hpm.mean_bound.trans hps).trans (by linarith)
  obtain ⟨hcm,hcb⟩ := hb.scale c
  obtain ⟨hym,hyb⟩ := hpm.add hcm
  refine ⟨p + c • b, c, hym, hyb.trans ?_, rfl, ?_, ?_⟩
  · rw [hcb]
    have hm := mul_le_mul hc h₁ (size_nonneg _ _) ((norm_nonneg _).trans hc)
    change size ρ p + _ ≤ _
    linarith
  · change p 0 + (-p 0 / b 0) * b 0 = 0
    rw [div_mul_cancel₀ _ (norm_pos_iff.mp hn), add_neg_cancel]
  · rw [conv_comm A, add_conv (weight_pos ρ) (weight_add hp) hpm.summable
      hcm.summable hA.summable, scale_conv, conv_comm b A, hi, conv_comm p A]
    unfold p
    rw [← conv_assoc (weight_pos ρ) (weight_add hp) hA.summable hb.summable hz.summable,
      hi, unit, unit_conv]

end KAM.I.Strip
