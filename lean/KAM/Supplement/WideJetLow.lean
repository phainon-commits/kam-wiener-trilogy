import KAM.Supplement.WideJets
import KAM.Supplement.BandInterpolation

/-! Low jets and interpolation below the current lattice. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter
open scoped Topology

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}

theorem band_low_jetR {ω C : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw)
    (reg : Shell.Regime ω 2 sp.γ C r) : ∃ K : ℝ, 0 < K ∧
    ∀ (j H : ℕ) (G : X), ‖G‖ ≤ Shell.small 2 C r → (H:ℝ) ≤ (sp.P j:ℝ)^(0.9999:ℝ) →
    ∀ m : ℕ, 2 ≤ m → m ≤ 3 →
      let Y := bandDerivative m (axis ω r 0 (proj H G))
      let ρ := (1/64:ℝ)/H
      Mem ρ Y ∧ size ρ Y ≤ K*(sp.P j:ℝ)^(((m:ℝ)+4-r)/2)*‖G‖ := by
  obtain ⟨K₀,hK₀,hcost⟩ := jet_refined_singleR sp
  let K := 120*512^3*Real.exp (4*Real.pi)*K₀^2
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro j H G hG hH m hm₂ hm₃
  let p : ℝ := sp.P j
  have hp : 0 < p := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hp₁ : 1 ≤ p := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hHQ : (H:ℝ) ≤ 2*(sp.Q j:ℝ) := hH.trans
    ((Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num : (0.9999:ℝ) ≤ 1.72)).trans
      (by linarith only [(sp.Q_bounds j).1]))
  let B n := K*p^(((m:ℝ)+4-r)/2)*(((n+1:ℕ):ℝ)^r*jetMass G (n+1))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB (n : ℕ) : 0 ≤ B n := by
    have hm := jetMass_nonneg G (n+1)
    dsimp [B]
    positivity
  have hAgg := jet_aggregate reg hw hG (N := H) (fun i => mode i^m) (fun _ => 0)
    (c := 1/64) (by norm_num) (b := B) (fun n _ => hB n) rfl (by intro _ _; simp)
    (fun n hn a ha => ?_)
  · cases H with
    | zero =>
      simp only [jet_proj_zero,jet_axis_zero hw r,bandDerivative,map_zero,mem_zero,size_zero,true_and]
      positivity
    | succ n =>
      have h := hAgg n 1 (Nat.lt_succ_self n) ⟨by norm_num,le_rfl⟩
      simp only [jetFamily,jetPrefix_one,sub_zero] at h
      change Mem ((1/64:ℝ)/((n+1:ℕ):ℝ)) (bandDerivative m (axis ω r 0 (proj (n+1) G))) ∧
        size ((1/64:ℝ)/((n+1:ℕ):ℝ)) (bandDerivative m (axis ω r 0 (proj (n+1) G))) ≤ _
      refine ⟨h.1,h.2.trans ?_⟩
      simp only [B,← Finset.mul_sum,jetMass_sum]
      exact mul_le_mul_of_nonneg_left (Wiener.proj_norm _ G) (by positivity)
  · let q := ((n+1:ℕ):ℝ)
    have hqH : q ≤ H := Nat.cast_le.mpr (Nat.succ_le_of_lt hn)
    have hqP := hqH.trans hH
    have hq : 0 < q := by dsimp [q]; positivity
    have hCol := band_low_column reg hw hG n ha (hcost j (n+1) (Nat.succ_pos n) (hqH.trans hHQ)) hm₃
    simp only [sub_zero]
    refine ⟨hCol.1,hCol.2.trans ?_⟩
    have hm₂' : (2:ℝ) ≤ m := Nat.cast_le.mpr hm₂
    have hm₃' : (m:ℝ) ≤ 3 := Nat.cast_le.mpr hm₃
    have hPow := band_low_power (m := (m:ℝ)) hp hq (by linarith [show r=5.01 by norm_num [r]])
      (by linarith [show r=5.01 by norm_num [r]])
    rw [Real.rpow_natCast] at hPow
    have hBase : (512:ℝ)^m ≤ 512^3 := pow_le_pow_right₀ (by norm_num) hm₃
    have hNorm := mul_le_mul_of_nonneg_left hPow
      (show 0 ≤ K*jetMass G (n+1) from mul_nonneg hK (jetMass_nonneg _ _))
    have hmass := jetMass_nonneg G (n+1)
    have hMono := mul_le_mul_of_nonneg_right hBase
      (show 0 ≤ 120*Real.exp (4*Real.pi)*(K₀*min (q^2) p)^2*q^m*jetMass G (n+1) by positivity)
    rw [jetScale,if_pos hqP]
    dsimp [B,K,q,p] at hNorm hMono ⊢
    nlinarith only [hNorm,hMono]

theorem band_small_curvatureR {ω C : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw)
    (reg : Shell.Regime ω 2 sp.γ C r) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ G : X,
    ‖G‖ ≤ rad (sp.P j) → jetA ω G (cut (sp.P j)) < (sp.P j:ℝ)^(-1.147:ℝ) →
    let H := ⌊(sp.P j:ℝ)^(0.8:ℝ)⌋₊
    let u := axis ω r 0 (proj H G)
    Mem 0 (bandDerivative 2 u) ∧ size 0 (bandDerivative 2 u) ≤ K*(sp.P j:ℝ)^(0.2785:ℝ) := by
  obtain ⟨K₀,hK₀,hU⟩ := jet_uniform_crossoverR sp reg
  obtain ⟨K₁,hK₁,hD⟩ := band_low_jetR sp reg
  refine ⟨K₀+K₁,by positivity,?_⟩
  filter_upwards [hU,sp.crossover_bracket,
    (tendsto_order.mp (jet_rad_tendstoR sp)).2 _ (Shell.small_pos 2 reg.positive r),
    sp.p_top.eventually (eventually_gt_atTop (1:ℝ))] with j hU hCut hSmall hp₁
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
