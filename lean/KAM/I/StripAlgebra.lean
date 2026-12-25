import KAM.I.StripConvolution

/-! Algebra laws for weighted convolution. -/
noncomputable section
namespace KAM.I.Strip

def spike (j : ℤ) (c : ℂ) (k : ℤ) : ℂ := if k = j then c else 0

theorem summable_spike (W : ℤ → ℝ) (j : ℤ) (c : ℂ) :
    Summable fun k => W k * ‖spike j c k‖ := by
  apply summable_of_ne_finset_zero (s := {j})
  intro k hk
  simp only [Finset.mem_singleton] at hk
  simp [spike, hk]

theorem sum_spike (W : ℤ → ℝ) (j : ℤ) (c : ℂ) :
    (∑' k, W k * ‖spike j c k‖) = W j * ‖c‖ := by
  rw [tsum_eq_single j (fun k hk => by simp [spike, hk])]
  simp [spike]

theorem spike_conv (j : ℤ) (c : ℂ) (f : ℤ → ℂ) (k : ℤ) :
    conv (spike j c) f k = c * f (k-j) := by
  unfold conv
  rw [tsum_eq_single j (fun i hi => by simp [spike, hi])]
  simp [spike]

@[simp] theorem unit_conv (f : ℤ → ℂ) : conv (spike 0 1) f = f := by
  funext k
  simp [spike_conv]

theorem conv_comm (f g : ℤ → ℂ) : conv f g = conv g f := by
  funext k
  let e : ℤ ≃ ℤ := ⟨fun i => k-i, fun i => k-i, by intro i; simp, by intro i; simp⟩
  unfold conv
  rw [← e.tsum_eq (fun j => g j * f (k-j))]
  apply tsum_congr
  intro i
  simp [e, mul_comm]

theorem scale_conv (a : ℂ) (f g : ℤ → ℂ) : conv (a • f) g = a • conv f g := by
  funext k
  simp only [conv, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

variable {W : ℤ → ℝ} {f g h : ℤ → ℂ}

theorem add_conv (hp : ∀ k, 0 < W k) (hs : ∀ i j, W (i+j) ≤ W i * W j)
    (hf : Summable fun k => W k * ‖f k‖) (hg : Summable fun k => W k * ‖g k‖)
    (hh : Summable fun k => W k * ‖h k‖) :
    conv (f+g) h = conv f h + conv g h := by
  funext k
  simp only [conv, Pi.add_apply, add_mul]
  exact ((weighted_conv hp hs hf hh).1 k).of_norm.tsum_add
    ((weighted_conv hp hs hg hh).1 k).of_norm

theorem conv_assoc (hp : ∀ k, 0 < W k) (hs : ∀ i j, W (i+j) ≤ W i * W j)
    (hf : Summable fun k => W k * ‖f k‖) (hg : Summable fun k => W k * ‖g k‖)
    (hh : Summable fun k => W k * ‖h k‖) :
    conv (conv f g) h = conv f (conv g h) := by
  funext k
  let C := ∑' l, W l * ‖h l‖
  let t := fun z : ℤ × ℤ => f z.1 * g z.2 * h (k-(z.1+z.2))
  have hu := hf.mul_of_nonneg hg (fun _ => mul_nonneg (hp _).le (norm_nonneg _))
    (fun _ => mul_nonneg (hp _).le (norm_nonneg _))
  have ht : Summable t := by
    refine Summable.of_norm_bounded ((hu.mul_right C).div_const (W k)) ?_
    rintro ⟨i,j⟩
    apply (le_div_iff₀' (hp k)).mpr
    have hw : W k ≤ W i * W j * W (k-(i+j)) := by
      have hw := hs (i+j) (k-(i+j))
      rw [add_sub_cancel] at hw
      exact hw.trans (mul_le_mul_of_nonneg_right (hs i j) (hp _).le)
    let l := k-(i+j)
    change W k * ‖f i * g j * h l‖ ≤ W i * ‖f i‖ * (W j * ‖g j‖) * C
    calc
      _ ≤ (W i * W j * W l) * ‖f i * g j * h l‖ :=
        mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ = W i * ‖f i‖ * (W j * ‖g j‖) * (W l * ‖h l‖) := by
        rw [norm_mul, norm_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hh.le_tsum l (fun _ _ => mul_nonneg (hp _).le (norm_nonneg _)))
        (mul_nonneg (mul_nonneg (hp _).le (norm_nonneg _))
          (mul_nonneg (hp _).le (norm_nonneg _)))
  have ht' : Summable (fun z => t (pairs z)) := pairs.summable_iff.mpr ht
  calc
    _ = ∑' z, t (pairs z) := by
      rw [ht'.tsum_prod]
      apply tsum_congr
      intro j
      simp only [t, pairs, Equiv.coe_fn_mk, add_sub_cancel, conv, tsum_mul_right]
    _ = ∑' z, t z := pairs.tsum_eq _
    _ = _ := by
      rw [ht.tsum_prod]
      apply tsum_congr
      intro i
      simp only [conv, t, mul_assoc, sub_add_eq_sub_sub, tsum_mul_left]

end KAM.I.Strip
