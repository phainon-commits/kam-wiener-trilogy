import KAM.I.StripComposition
import KAM.I.StripDifference

/-! Lipschitz estimates in the analytic Wiener norm. -/
noncomputable section
namespace KAM.I.Strip

variable {ρ R : ℝ} {f g u v : Seq}

theorem exp_diff (hf : Mem ρ f) (hg : Mem ρ g) (hp : 0 ≤ ρ)
    (hu : size ρ f ≤ R) (hv : size ρ g ≤ R) :
    size ρ (expSeq f - expSeq g) ≤ Real.exp R * size ρ (f-g) := by
  obtain ⟨ha,sa,_⟩ := hf.exp_majorant hp
  obtain ⟨hb,sb,_⟩ := hg.exp_majorant hp
  have he (n : ℕ) :
      size ρ (expTerm f (n+1) - expTerm g (n+1)) ≤
        R^n / n.factorial * size ρ (f-g) := by
    have h := ((hf.power_bound hp (n+1)).1.sub (hg.power_bound hp (n+1)).1).1
    rw [expTerm, expTerm, ← smul_sub, (h.scale _).2, norm_inv, Complex.norm_natCast,
      inv_mul_eq_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    refine (div_le_div_of_nonneg_right (power_diff hf hg hp hu hv n) (by positivity)).trans_eq ?_
    field_simp
  have h₀ (n : ℕ) := ((ha n).sub (hb n)).2
  have hs := Summable.of_nonneg_of_le
    (fun n => size_nonneg ρ (expTerm f n - expTerm g n)) h₀ (sa.add sb)
  have hs' := (summable_nat_add_iff 1).mpr hs
  have ht := (NormedSpace.expSeries_div_hasSum_exp R).mul_right (size ρ (f-g))
  refine (series_diff ha hb sa sb).trans ?_
  rw [hs.tsum_eq_zero_add, show expTerm f 0 = expTerm g 0 by simp [expTerm, power],
    sub_self, size_zero, zero_add, Real.exp_eq_exp_ℝ]
  exact (hs'.tsum_le_tsum he ht.summable).trans_eq ht.tsum_eq

theorem comp_term_diff (hu : Mem ρ u) (hv : Mem ρ v) (hp : 0 ≤ ρ)
    (h₁ : size ρ u ≤ R) (h₂ : size ρ v ≤ R) (f : Seq) (k : ℤ) :
    size ρ (compTerm f u k - compTerm f v k) ≤
      mass (ρ+R) (Coeff.diagonal mode f) k * size ρ (u-v) := by
  let a := mode k
  have hm := hu.scale a
  have hn := hv.scale a
  have he := (hm.1.exp_bound hp).1
  have hq := (hn.1.exp_bound hp).1
  have hw := mem_spike ρ k (f k)
  have ht := exp_diff hm.1 hn.1 hp
    (hm.2.trans_le (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)))
    (hn.2.trans_le (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)))
  rw [← smul_sub, ((hu.sub hv).1.scale _).2] at ht
  unfold compTerm
  rw [conv_comm (spike k (f k)), conv_comm (spike k (f k)), ← he.sub_conv hq hw hp]
  refine (((he.sub hq).1.product hw hp).2.trans
    (mul_le_mul_of_nonneg_right ht (size_nonneg _ _))).trans_eq ?_
  have hr : Real.exp (‖a‖ * R) = weight R k := by
    unfold a weight
    rw [norm_mode, mul_right_comm]
  rw [hr, size_spike, mass, weight_split, Coeff.diagonal_apply, norm_mul]
  unfold a
  ring

theorem compose_diff (hu : Mem ρ u) (hv : Mem ρ v) (hp : 0 ≤ ρ)
    (h₁ : size ρ u ≤ R) (h₂ : size ρ v ≤ R)
    (hf : Mem (ρ+R) f) (hd : Mem (ρ+R) (Coeff.diagonal mode f)) :
    size ρ (compose f u - compose f v) ≤
      size (ρ+R) (Coeff.diagonal mode f) * size ρ (u-v) := by
  have hs (w : Seq) (hw : Mem ρ w) (hb : size ρ w ≤ R) :
      Summable fun k => size ρ (compTerm f w k) :=
    Summable.of_nonneg_of_le (fun _ => size_nonneg _ _)
      (fun k => (hw.comp_term hp f k).2)
      (hf.restrict (add_le_add_right hb ρ)).1.summable
  have ha := fun k => (hu.comp_term hp f k).1
  have hb := fun k => (hv.comp_term hp f k).1
  have he := comp_term_diff hu hv hp h₁ h₂ f
  have ht := hd.summable.mul_right (size ρ (u-v))
  have hc := Summable.of_nonneg_of_le (fun _ => size_nonneg _ _) he ht
  exact (series_diff ha hb (hs u hu h₁) (hs v hv h₂)).trans
    ((hc.tsum_le_tsum he ht).trans_eq tsum_mul_right)

end KAM.I.Strip
