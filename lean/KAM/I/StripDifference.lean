import KAM.I.StripPower

/-! Difference estimates for functions of the Fourier coefficients. -/
noncomputable section
namespace KAM.I.Strip

variable {ρ : ℝ} {f g h : Seq}

theorem Mem.sub (hf : Mem ρ f) (hg : Mem ρ g) :
    Mem ρ (f - g) ∧ size ρ (f - g) ≤ size ρ f + size ρ g := by
  have h := hf.add (hg.scale (-1)).1
  rw [(hg.scale (-1)).2, norm_neg, norm_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h
  exact h

theorem Mem.sub_conv (hf : Mem ρ f) (hg : Mem ρ g) (hh : Mem ρ h) (hp : 0 ≤ ρ) :
    conv (f-g) h = conv f h - conv g h := by
  have he := add_conv (weight_pos ρ) (weight_add hp) hf.summable
    (hg.scale (-1)).1.summable hh.summable
  rw [scale_conv, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at he
  exact he

theorem size_zero (ρ : ℝ) : size ρ 0 = 0 := by simp [size, mass]

theorem series_diff {ι : Type*} {a b : ι → Seq} (ha : ∀ i, Mem ρ (a i))
    (hb : ∀ i, Mem ρ (b i)) (sa : Summable fun i => size ρ (a i))
    (sb : Summable fun i => size ρ (b i)) :
    size ρ (series a - series b) ≤ ∑' i, size ρ (a i - b i) := by
  have he : series a - series b = series (fun i => a i - b i) := by
    funext k
    simp only [series, Pi.sub_apply]
    exact ((series_columns ha sa k).of_norm.tsum_sub (series_columns hb sb k).of_norm).symm
  rw [he]
  exact (series_bound (fun i => ((ha i).sub (hb i)).1)
    (Summable.of_nonneg_of_le (fun _ => size_nonneg _ _)
      (fun i => ((ha i).sub (hb i)).2) (sa.add sb))).2

theorem power_diff (hf : Mem ρ f) (hg : Mem ρ g) (hp : 0 ≤ ρ)
    {R : ℝ} (hu : size ρ f ≤ R) (hv : size ρ g ≤ R) (n : ℕ) :
    size ρ (power f (n+1) - power g (n+1)) ≤
      ((n:ℝ)+1) * R^n * size ρ (f-g) := by
  have hr := (size_nonneg _ _).trans hu
  have hd := size_nonneg ρ (f-g)
  induction n with
  | zero => simp [power]
  | succ n ih =>
    have h₁ := (hf.power_bound hp (n+1)).1
    have h₂ := (hg.power_bound hp (n+1)).1
    have h₃ := (h₁.sub h₂).1.product hf hp
    have h₄ := (hf.sub hg).1.product h₂ hp
    have he : power f (n+1+1) - power g (n+1+1) =
        conv (power f (n+1) - power g (n+1)) f + conv (f-g) (power g (n+1)) := by
      change conv (power f (n+1)) f - conv (power g (n+1)) g = _
      rw [h₁.sub_conv h₂ hf hp,
        hf.sub_conv hg h₂ hp, conv_comm f, conv_comm g, sub_add_sub_cancel]
    rw [he]
    refine (h₃.1.add h₄.1).2.trans ?_
    have hb : size ρ (power g (n+1)) ≤ R^(n+1) :=
      (hg.power_bound hp _).2.trans (pow_le_pow_left₀ (size_nonneg _ _) hv _)
    refine (add_le_add (h₃.2.trans (mul_le_mul ih hu (size_nonneg _ _) (by positivity)))
      (h₄.2.trans (mul_le_mul_of_nonneg_left hb hd))).trans_eq ?_
    rw [Nat.cast_succ]
    ring

end KAM.I.Strip
