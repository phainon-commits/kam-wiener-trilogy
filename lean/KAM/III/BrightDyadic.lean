import KAM.III.BrightLow
import KAM.III.BrightWeight
import KAM.III.LedgerRationalLambda

/-! Exact dyadic telescoping of the low and high curvature weights. -/
noncomputable section
namespace KAM.III.Bright
open Filter Finset

theorem dyadic_weight_sum (g : ℝ → ℝ) (T x : ℝ) (m : ℕ) :
    lowWeight g T x + ∑ i ∈ range m, weight g (T*(2:ℝ)^i) x =
      1-χ (g x/(T*(2:ℝ)^m)) := by
  induction m with
  | zero => simp [lowWeight]
  | succ m ih =>
    rw [sum_range_succ,← add_assoc,ih,weight]
    rw [show 2*(T*(2:ℝ)^m)=T*(2:ℝ)^(m+1) by rw [pow_succ]; ring]
    ring

theorem dyadic_layers_eventually (C : ℝ) : ∀ᶠ P : ℝ in atTop,
    ∃ (m : ℕ) (w : ℕ → ℝ), (m:ℝ) ≤ P^(0.000005:ℝ) ∧
      (∀ i < m, 0 ≤ w i ∧ w i ≤ 0.00958) ∧
      ∀ g : ℝ → ℝ, (∀ x, |g x| ≤ C*P^(0.495:ℝ)) →
      ∀ x, lowWeight g (Positive.kappa P) x +
        ∑ i ∈ range m, weight g (layerThreshold P (w i)) x = 1 := by
  let b : ℝ := 0.0095798
  let e : ℝ := 0.0000025
  let J : ℝ := b/(Real.log 2*e)+1
  have he : 0 < e := by norm_num [e]
  have hb : 0 < b := by norm_num [b]
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ := (tendsto_rpow_atTop he).eventually (eventually_ge_atTop J)
  have hC := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0000002)).eventually
    (eventually_ge_atTop C)
  filter_upwards [eventually_ge_atTop (2:ℝ),hJ,hC] with P hP hJP hCP
  have hP₁ : 1 < P := lt_of_lt_of_le (by norm_num) hP
  have hp : 0 < P := zero_lt_one.trans hP₁
  have hlogP : 0 < Real.log P := Real.log_pos hP₁
  let A := b*Real.log P/Real.log 2
  let m := ⌈A⌉₊
  let w (i : ℕ) := (i:ℝ)*Real.log 2/Real.log P
  have hA : 0 ≤ A := by unfold A; positivity
  have hm0 : A ≤ (m:ℝ) := Nat.le_ceil _
  have hm1 : (m:ℝ) < A+1 := Nat.ceil_lt_add_one hA
  have hPe : 1 ≤ P^e := Real.one_le_rpow hP₁.le he.le
  have hm : (m:ℝ) ≤ P^(0.000005:ℝ) := by
    have H := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp e)
    rw [Real.log_rpow hp] at H
    have HL : Real.log P ≤ P^e/e := (le_div_iff₀ he).mpr (by linarith)
    have HA : A ≤ (b/(Real.log 2*e))*P^e := by
      unfold A
      calc
        _ ≤ b*(P^e/e)/Real.log 2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left HL hb.le) hlog₂.le
        _ = _ := by ring
    calc
      _ ≤ A+1 := hm1.le
      _ ≤ J*P^e := by unfold J; rw [add_mul,one_mul]; exact add_le_add HA hPe
      _ ≤ P^e*P^e := mul_le_mul_of_nonneg_right hJP (by positivity)
      _ = _ := by rw [← Real.rpow_add hp]; norm_num [e]
  have hwi (i : ℕ) (hi : i < m) : w i ≤ b := by
    have hci : (i:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
    have hl : (i:ℝ) ≤ A := by linarith
    unfold w
    exact (div_le_iff₀ hlogP).mpr ((le_div_iff₀ hlog₂).mp hl)
  have hwm : b ≤ w m := by
    unfold w
    exact (le_div_iff₀ hlogP).mpr ((div_le_iff₀ hlog₂).mp hm0)
  have scale (i : ℕ) : layerThreshold P (w i) = Positive.kappa P*(2:ℝ)^i := by
    unfold layerThreshold
    rw [show (0.5:ℝ)-rationalA+w i = (0.5-rationalA)+w i by ring,Real.rpow_add hp]
    have hB : P^(0.5-rationalA) = Positive.kappa P := by
      rw [Positive.kappa_pow hp]
      congr 1
      unfold rationalA
      ring
    have hW : w i = logPower P ((2:ℝ)^i) := by simp [w,logPower,Real.log_pow]
    rw [hB,hW,rpow_logPower hP₁ (by positivity)]
  have htop : C*P^(0.495:ℝ) ≤ Positive.kappa P*(2:ℝ)^m := by
    rw [← scale]
    calc
      _ ≤ P^(0.0000002:ℝ)*P^(0.495:ℝ) := mul_le_mul_of_nonneg_right hCP (by positivity)
      _ = P^(0.4950002:ℝ) := by rw [← Real.rpow_add hp]; norm_num
      _ ≤ _ := by
        unfold layerThreshold
        apply Real.rpow_le_rpow_of_exponent_le hP₁.le
        have hnum : (0.4950002:ℝ) ≤ 0.5-rationalA+b := by norm_num [rationalA,alpha,b₀,b]
        exact hnum.trans (add_le_add_right hwm _)
  refine ⟨m,w,hm,fun i hi => ⟨by unfold w; positivity,(hwi i hi).trans (by norm_num [b])⟩,?_⟩
  intro g hg x
  simp_rw [scale]
  rw [dyadic_weight_sum]
  have ht : 0 < Positive.kappa P*(2:ℝ)^m := by
    rw [← scale]
    unfold layerThreshold
    positivity
  have hχ : |g x/(Positive.kappa P*(2:ℝ)^m)| ≤ 2 := by
    rw [abs_div,abs_of_pos ht]
    exact (div_le_iff₀ ht).mpr ((hg x).trans (htop.trans (by linarith)))
  rw [cutoff_zero hχ,sub_zero]

end KAM.III.Bright
