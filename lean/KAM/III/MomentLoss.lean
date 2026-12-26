import KAM.III.MomentScale

/-! Arbitrary real powers inside a spare analytic strip. -/
noncomputable section
namespace KAM.III.Moment
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux


variable {W V : ℤ → ℝ} {f g : Strip.Seq} {a b c ρ σ R U : ℝ} {d : ℕ}


variable {n θ : ℝ}

def loss (d : ℕ) (θ c : ℝ) := 2^d*(1+Strip.rate θ c)
def price (θ n U : ℝ) := 1+(n/U)^θ

theorem loss_pos (d : ℕ) (ht : 0 ≤ θ) (hc : 0 < c) : 0 < loss d θ c := by
  unfold loss Strip.rate; positivity

theorem price_pos (θ : ℝ) (hn : 0 < n) (hu : 0 < U) : 0 < price θ n U := by
  unfold price; positivity

theorem scale_spare (hu : 0 < U) (hn : 0 < n) (hc : 0 < c) (ht : 0 ≤ θ) (i : ℤ) :
    (|(i:ℝ)|/U)^θ ≤ Strip.rate θ c * (n/U)^θ * weight (c/n) i := by
  have h := power_loss ht (div_pos hc hn) i
  rw [Real.div_rpow (abs_nonneg _) hu.le,Real.div_rpow hn.le hu.le]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  unfold Strip.rate
  rw [Real.div_rpow hc.le hn.le]
  field_simp

theorem scaled_spare_hi (hu : 0 < U) (hn : 0 < n) (hc : 0 < c)
    (ht : (d:ℝ) ≤ θ) (i : ℤ) (hi : U ≤ |(i:ℝ)|) :
    (step U i)^d ≤ loss d θ c * (n/U)^θ * weight (c/n) i := by
  have hθ := (Nat.cast_nonneg d).trans ht
  have hx : 1 ≤ |(i:ℝ)|/U := (one_le_div hu).mpr hi
  have hy : step U i ≤ 2*(|(i:ℝ)|/U) := by unfold step; linarith
  have hh := Real.rpow_le_rpow_of_exponent_le hx ht
  rw [Real.rpow_natCast] at hh
  refine (pow_le_pow_left₀ (step_pos hu i).le hy d).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (hh.trans (scale_spare hu hn hc hθ i)) (by positivity :
    (0:ℝ) ≤ 2^d)).trans ?_
  rw [← mul_assoc,← mul_assoc,loss]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
    (by positivity)) (weight_pos ..).le

theorem scaled_spare (hu : 0 < U) (hn : 0 < n) (hc : 0 < c)
    (ht : (d:ℝ) ≤ θ) (i : ℤ) :
    (step U i)^d ≤ loss d θ c * price θ n U * weight (c/n) i := by
  have hθ := (Nat.cast_nonneg d).trans ht
  rcases le_total U |(i:ℝ)| with hi|hi
  · exact (scaled_spare_hi hu hn hc ht i hi).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (loss_pos _ hθ hc).le)
      (weight_pos ..).le)
  have hx := (div_le_one hu).mpr hi
  have hy : step U i ≤ 2 := by unfold step; linarith
  have h₁ : 1 ≤ price θ n U := le_add_of_nonneg_right (by positivity)
  have h₂ : (2:ℝ)^d ≤ loss d θ c := le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (by unfold Strip.rate; positivity))
  exact (pow_le_pow_left₀ (step_pos hu i).le hy d).trans (h₂.trans
    ((le_mul_of_one_le_right (loss_pos _ hθ hc).le h₁).trans
      (le_mul_of_one_le_right (mul_nonneg (loss_pos _ hθ hc).le (zero_le_one.trans h₁))
        (weight_ge_one (by positivity) _))))

theorem from_strip (hu : 0 < U) (hn : 0 < n) (hc : 0 < c)
    (ht : (d:ℝ) ≤ θ) (hh : ρ+c/n ≤ σ) (hf : Mem σ f) (hb : size σ f ≤ a) :
    Control d U ρ f (loss d θ c * price θ n U * a) := by
  have hp := loss_pos d ((Nat.cast_nonneg d).trans ht) hc
  have hq := price_pos θ hn hu
  refine (strip hf hb).compare (scaled_pos hu) (by positivity) ?_
  intro i
  rw [scaled,← mul_assoc (loss d θ c * price θ n U)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (scaled_spare hu hn hc ht i) (weight_pos ..).le).trans ?_
  rw [mul_left_comm,← weight_split]
  exact mul_le_mul_of_nonneg_left (weight_mono hh i) (by positivity)

end KAM.III.Moment
