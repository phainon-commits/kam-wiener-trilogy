import KAM.Supplement.BandLowJets
import KAM.Supplement.JetAsymptotic

/-! The small real displacement improves the curvature of the low physical
background by interpolation in Fourier rows. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III Filter
open scoped Topology
open Wiener (X proj)

theorem band_interp_derivative {u : Seq} {M : ℝ} (hM : 0 < M)
    (hu : Mem 0 u) (h₃ : Mem 0 (bandDerivative 3 u)) :
    Mem 0 (bandDerivative 2 u) ∧ size 0 (bandDerivative 2 u) ≤
      M^2*size 0 u + M⁻¹*size 0 (bandDerivative 3 u) := by
  have hsum := (hu.summable.mul_left (M^2)).add (h₃.summable.mul_left M⁻¹)
  have hrow (i : ℤ) : mass 0 (bandDerivative 2 u) i ≤
      M^2*mass 0 u i + M⁻¹*mass 0 (bandDerivative 3 u) i := by
    simp only [mass,weight_real,one_mul,bandDerivative,Coeff.diagonal_apply,norm_mul,norm_pow]
    by_cases hi : ‖mode i‖ ≤ M
    · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hi _) (norm_nonneg _)).trans ?_
      exact le_add_of_nonneg_right (by positivity)
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      have hh := mul_le_mul_of_nonneg_right (le_of_not_ge hi) (sq_nonneg ‖mode i‖)
      have h := (le_inv_mul_iff₀ hM).mpr (show M*‖mode i‖^2 ≤ ‖mode i‖^3 by nlinarith only [hh])
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h (norm_nonneg (u i))
  have h₂ := Summable.of_nonneg_of_le (mass_nonneg _ _) hrow hsum
  refine ⟨h₂,(h₂.tsum_le_tsum hrow hsum).trans_eq ?_⟩
  rw [(hu.summable.mul_left (M^2)).tsum_add (h₃.summable.mul_left M⁻¹),tsum_mul_left,tsum_mul_left]
  rfl

theorem band_small_curvature {ω C : ℝ} {hw : Irrational ω} (sp : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ G : X,
    ‖G‖ ≤ rad (sp.P j) → jetA ω G (cut (sp.P j)) < (sp.P j:ℝ)^(-1.147:ℝ) →
    let H := ⌊(sp.P j:ℝ)^(0.8:ℝ)⌋₊
    let u := axis ω r 0 (proj H G)
    Mem 0 (bandDerivative 2 u) ∧ size 0 (bandDerivative 2 u) ≤ K*(sp.P j:ℝ)^(0.2785:ℝ) := by
  obtain ⟨K₀,hK₀,hU⟩ := jet_uniform_crossover sp reg
  obtain ⟨K₁,hK₁,hD⟩ := band_low_jet sp reg
  refine ⟨K₀+K₁,by positivity,?_⟩
  filter_upwards [hU,Profile.crossover_bracket sp,
    (tendsto_order.mp (jet_rad_tendsto sp)).2 _ (Shell.small_pos 2 reg.positive r),
    (Flow.p_top sp).eventually (eventually_gt_atTop (1:ℝ))] with j hU hCut hSmall hp₁
  intro G hG hA
  let p : ℝ := sp.P j
  let H := ⌊p^(0.8:ℝ)⌋₊
  let N := cut (sp.P j)
  let u := axis ω r 0 (proj H G)
  have hp : 0 < p := zero_lt_one.trans hp₁
  have hHpow : (H:ℝ) ≤ p^(0.8:ℝ) := Nat.floor_le (by positivity)
  have hH : 0 < H := Nat.floor_pos.mpr (Real.one_le_rpow hp₁.le (by norm_num))
  have hHP : H < sp.P j := Nat.cast_lt.mp (hHpow.trans_lt (by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hp₁
      (by norm_num : (0.8:ℝ) < 1)))
  have hHN : H ≤ N := by dsimp [N,cut]; omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
  have hN : H = n+1 := hn
  have hu' := (hU G hG).1 n 1 (lt_of_lt_of_le (by rw [hN]; exact Nat.lt_succ_self n) hHN)
    ⟨by norm_num,le_rfl⟩
  have hu : Mem 0 u ∧ size 0 u ≤ K₀*p^(-1.147:ℝ) := by
    rw [← hN] at hu'
    have hh := hu'.1.restrict (by positivity : 0 ≤ (1/128:ℝ)/(H:ℝ))
    refine ⟨?_,?_⟩
    · simpa only [jetU,jetPrefix_one,← hN,u] using hh.1
    · exact (show size 0 u ≤ K₀*jetA ω G N by simpa only [jetU,jetPrefix_one,← hN,u] using hh.2.trans hu'.2).trans
        (mul_le_mul_of_nonneg_left hA.le hK₀.le)
  have hH' := hHpow.trans (Real.rpow_le_rpow_of_exponent_le hp₁.le (by norm_num : (0.8:ℝ) ≤ 0.9999))
  have h₃ := hD j H G (hG.trans hSmall.le) hH' 3 (by decide) le_rfl
  have h₃' := h₃.1.restrict (by positivity : 0 ≤ (1/64:ℝ)/(H:ℝ))
  have hh₃ : size 0 (bandDerivative 3 u) ≤ K₁*p^(0.991:ℝ) := by
    refine (h₃'.2.trans h₃.2).trans ?_
    rw [show ((((3:ℕ):ℝ)+4-r)/2) = 0.995 by norm_num [r]]
    refine (mul_le_mul_of_nonneg_left hG (by positivity)).trans_eq ?_
    change K₁*p^(0.995:ℝ)*p^(-0.004:ℝ)=_
    rw [mul_assoc,← Real.rpow_add hp]
    norm_num
  let M := p^(0.7125:ℝ)
  have hM : 0 < M := Real.rpow_pos_of_pos hp _
  have h := band_interp_derivative hM hu.1 h₃'.1
  refine ⟨h.1,h.2.trans ((add_le_add (mul_le_mul_of_nonneg_left hu.2 (sq_nonneg M))
    (mul_le_mul_of_nonneg_left hh₃ (inv_nonneg.mpr hM.le))).trans ?_)⟩
  have he₁ : M^2*(K₀*p^(-1.147:ℝ)) = K₀*p^(0.278:ℝ) := by
    dsimp [M]
    rw [← Real.rpow_two (p^(0.7125:ℝ)),← Real.rpow_mul hp.le,mul_left_comm,← Real.rpow_add hp]
    norm_num
  have he₂ : M⁻¹*(K₁*p^(0.991:ℝ)) = K₁*p^(0.2785:ℝ) := by
    dsimp [M]
    rw [← Real.rpow_neg hp.le,mul_left_comm,← Real.rpow_add hp]
    norm_num
  rw [he₁,he₂,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hp₁.le (by norm_num)) hK₀.le) le_rfl

end KAM.Supplement
