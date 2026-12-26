import KAM.III.ProfileRealizationScale
import KAM.III.ProfileForceFourier

/-! Costs of the preliminary pullback at the two derivative orders. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.II Filter

theorem preliminary_scale {A B C : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ P : ℝ in atTop,
      ∀ (D : ℕ) (a d : ℝ), P^(0.281:ℝ)/4 ≤ (D:ℝ) → (D:ℝ) ≤ P^(0.281:ℝ) →
        |a| ≤ B*P^(-1.0009:ℝ) → |d| ≤ (D:ℝ)⁻¹ →
      let ε := P^(-0.00002:ℝ)
      let M := ⌊P^(0.8:ℝ)⌋₊
      0 < ε ∧ ε ≤ 1/2 ∧ 0 < M ∧
      |a| *(D:ℝ)*A*ε⁻¹^25 ≤ 1/2 ∧
      forceSeriesMass*(D:ℝ)^r*(C*|a| *ε⁻¹^10*d^2) ≤ E*P^(-0.1548:ℝ) ∧
      forceSeriesMass*(D:ℝ)^r*(C*|a| *ε⁻¹^26*d^2)*((D:ℝ)/(M:ℝ))^16 ≤ E*P^(-8:ℝ) := by
  let E := forceSeriesMass*C*B*(16:ℝ)*(2:ℝ)^16
  have hE : 0 ≤ E := by unfold E; positivity [forceSeriesMass_nonneg]
  refine ⟨E,hE,?_⟩
  have hLarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.7194)).eventually
    (eventually_ge_atTop (2*(B*A)))
  have hEps := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.00002)).eventually
    (eventually_ge_atTop (2:ℝ))
  have hFloor := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.8)).eventually
    (eventually_ge_atTop (2:ℝ))
  filter_upwards [eventually_ge_atTop (1:ℝ),hLarge,hEps,hFloor] with P hP hLarge hEps hFloor
  intro D a d hD hD' ha hd
  let ε := P^(-0.00002:ℝ)
  let M := ⌊P^(0.8:ℝ)⌋₊
  have hp := zero_lt_one.trans_le hP
  have hd₀ : 0 < (D:ℝ) := (by positivity : 0 < P^(0.281:ℝ)/4).trans_le hD
  have hM : P^(0.8:ℝ)/2 ≤ (M:ℝ) := by
    have H := Nat.lt_floor_add_one (P^(0.8:ℝ))
    change P^(0.8:ℝ) < (M:ℝ)+1 at H
    linarith only [H,hFloor]
  have hM₀ : 0 < (M:ℝ) := (by positivity : 0 < P^(0.8:ℝ)/2).trans_le hM
  have hε : 0 < ε := by unfold ε; positivity
  have hεinv (n : ℕ) : ε⁻¹^n = P^((0.00002:ℝ)*(n:ℝ)) := by
    have hεE : ε⁻¹ = P^(0.00002:ℝ) := by
      unfold ε
      rw [← Real.rpow_neg hp.le]
      norm_num
    rw [hεE,← Real.rpow_natCast (P^(0.00002:ℝ)) n,← Real.rpow_mul hp.le]
  have hw : ε ≤ 1/2 := by
    rw [show ε = (P^(0.00002:ℝ))⁻¹ by unfold ε; rw [← Real.rpow_neg hp.le]]
    have h := (inv_le_inv₀ (by positivity : 0 < P^(0.00002:ℝ)) (by norm_num : 0 < (2:ℝ))).mpr hEps
    simpa only [one_div] using h
  have hSmall : |a| *(D:ℝ)*A*ε⁻¹^25 ≤ 1/2 := by
    have H := mul_le_mul ha hD' hd₀.le (by positivity : 0 ≤ B*P^(-1.0009:ℝ))
    calc
      _ ≤ (B*P^(-1.0009:ℝ)*P^(0.281:ℝ))*A*ε⁻¹^25 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H (zero_le_one.trans hA)) (by positivity)
      _ = B*A/P^(0.7194:ℝ) := by
        rw [hεinv]
        calc
          _ = (B*A)*((P^(-1.0009:ℝ)*P^(0.281:ℝ))*P^((0.00002:ℝ)*(25:ℝ))) := by ring
          _ = _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp,div_eq_mul_inv,← Real.rpow_neg hp.le]; norm_num
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by linarith only [hLarge])
  have hdSq := pow_le_pow_left₀ (abs_nonneg d) hd 2
  rw [sq_abs] at hdSq
  have hdPow : (D:ℝ)^r*d^2 ≤ P^(0.84581:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hdSq (by positivity)).trans ?_
    rw [show ((D:ℝ)⁻¹)^2 = (D:ℝ)^(-2:ℝ) by
      rw [Real.rpow_neg hd₀.le,Real.rpow_two,inv_pow],← Real.rpow_add hd₀]
    refine (Real.rpow_le_rpow hd₀.le hD' (by norm_num [r])).trans_eq ?_
    rw [← Real.rpow_mul hp.le]
    norm_num [r]
  have hBase (n : ℕ) :
      forceSeriesMass*(D:ℝ)^r*(C*|a| *ε⁻¹^n*d^2) ≤
        (forceSeriesMass*C*B)*P^((-0.15509:ℝ)+0.00002*(n:ℝ)) := by
    rw [show forceSeriesMass*(D:ℝ)^r*(C*|a| *ε⁻¹^n*d^2)=
        (forceSeriesMass*C)*(((D:ℝ)^r*d^2)*|a| *ε⁻¹^n) by ring]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul hdPow ha (abs_nonneg _) (by positivity)) (by positivity))
      (by positivity [forceSeriesMass_nonneg])).trans_eq ?_
    rw [hεinv]
    calc
      _ = (forceSeriesMass*C*B)*((P^(0.84581:ℝ)*P^(-1.0009:ℝ))*P^(0.00002*(n:ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp]; norm_num
  refine ⟨hε,hw,Nat.cast_pos.mp hM₀,hSmall,?_,?_⟩
  · refine (hBase 10).trans ?_
    have H : P^((-0.15509:ℝ)+0.00002*(10:ℝ)) ≤ P^(-0.1548:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
    exact mul_le_mul (by unfold E; linarith [show 0≤forceSeriesMass*C*B by positivity [forceSeriesMass_nonneg]])
      H (by positivity) hE
  · have hRatio : (D:ℝ)/(M:ℝ) ≤ 2*P^(-0.519:ℝ) := by
      refine (div_le_div₀ (hd₀.le.trans hD') hD' (by positivity : 0<P^(0.8:ℝ)/2) hM).trans_eq ?_
      calc
        _ = 2*(P^(0.281:ℝ)/P^(0.8:ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_sub hp]; norm_num
    have hPow := pow_le_pow_left₀ (by positivity : 0≤(D:ℝ)/(M:ℝ)) hRatio 16
    refine (mul_le_mul (hBase 26) hPow (by positivity) (by positivity [forceSeriesMass_nonneg])).trans ?_
    rw [mul_pow,← Real.rpow_natCast (P^(-0.519:ℝ)),← Real.rpow_mul hp.le]
    calc
      _ = (forceSeriesMass*C*B*2^16)*(P^((-0.15509:ℝ)+0.00002*(26:ℝ))*P^((-0.519:ℝ)*(16:ℝ))) := by ring
      _ ≤ E*P^(-8:ℝ) := by
        rw [← Real.rpow_add hp]
        apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le hP (by norm_num)) (by positivity) hE
        unfold E
        linarith only [show 0≤forceSeriesMass*C*B by positivity [forceSeriesMass_nonneg]]

end KAM.III.Profile
