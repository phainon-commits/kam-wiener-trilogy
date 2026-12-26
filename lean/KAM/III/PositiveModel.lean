import KAM.III.PositiveCutoff

/-! Model estimates needed in the upper-range application of the positive window. -/
noncomputable section
namespace KAM.III.Positive
open KAM.I.Strip KAM.II.Packet MeasureTheory Set

structure UpperModel (P U B : ℕ) (C : ℝ) (c : ℤ → ℂ) (g χ dχ dd dd₀ ddd₀ : ℝ → ℝ) : Prop where
  C_ge_one : 1 ≤ C
  U_bound : (U:ℝ) ≤ C*(P:ℝ)^(0.5:ℝ)
  degree_bound : (B:ℝ)+1 ≤ C*(P:ℝ)^(0.00193:ℝ)
  polynomial_real : ∀ z : ℝ, (poly (degreeBand B) c z).im = 0
  profile_bound : ∀ z : ℝ, |g z| ≤ C*(P:ℝ)^(0.495:ℝ)
  approximation : ∀ z : ℝ, |trig B c z-g z| ≤ kappa P/100
  cutoff_deriv : ∀ z, HasDerivAt χ (dχ z) z
  cutoff_continuous : Continuous dχ
  cutoff_deriv_bound : ∀ z, |dχ z| ≤ C
  cutoff_range : ∀ z, χ z ∈ Icc (0:ℝ) 1
  cutoff_one : ∀ z, 3 ≤ |z| → χ z = 1
  main_second : ∀ x, |dd₀ x| ≤ C*(|g ((U:ℝ)*x)|+(P:ℝ)^(0.0484:ℝ))
  main_third : ∀ x, HasDerivAt dd₀ (ddd₀ x) x
  main_third_bound : ∀ x, |ddd₀ x| ≤ C*(P:ℝ)^(0.995:ℝ)
  correction_second : ∀ x, |dd x-dd₀ x| ≤ C

theorem UpperModel.C_nonneg {P U B C c g χ dχ dd dd₀ ddd₀}
    (h : UpperModel P U B C c g χ dχ dd dd₀ ddd₀) : 0 ≤ C :=
  zero_le_one.trans h.C_ge_one

theorem UpperModel.polynomial_bound {P U B C c g χ dχ dd dd₀ ddd₀}
    (h : UpperModel P U B C c g χ dχ dd dd₀ ddd₀) (hp : (1:ℝ) ≤ P) (z : ℝ) :
    |trig B c z| ≤ (2*C)*(P:ℝ)^(0.495:ℝ) := by
  have hp' := zero_lt_one.trans_le hp
  have hκ : kappa P ≤ (P:ℝ)^(0.495:ℝ) := by
    rw [kappa_pow hp']
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num [b₀,alpha])
  have hκpos := zero_lt_one.trans_le (kappa_ge hp)
  have he : kappa P/100 ≤ C*(P:ℝ)^(0.495:ℝ) := by
    have hk := mul_le_mul_of_nonneg_right h.C_ge_one (Real.rpow_nonneg hp'.le (0.495:ℝ))
    nlinarith only [hκ,hκpos,hk]
  have htri := abs_add_le (trig B c z-g z) (g z)
  rw [sub_add_cancel] at htri
  nlinarith only [htri,h.approximation z,h.profile_bound z,he]

theorem up_curv {P U B : ℕ} {C : ℝ} {c : ℤ → ℂ} {g χ dχ dd dd₀ ddd₀ : ℝ → ℝ}
    (h : UpperModel P U B C c g χ dχ dd dd₀ ddd₀) (hp : (1:ℝ) ≤ P) (u : ℝ)
    (hu : ∃ q ∈ tsupport (lowAmplitude χ B U c (kappa P)), |u-q| ≤ 2*radius P) :
    |dd u| ≤ 8*C*kappa P := by
  obtain ⟨q,hq,hd⟩ := hu
  have hκ := kappa_ge hp
  have hκ' : 0 < kappa P := zero_lt_one.trans_le hκ
  have hs := support_cutoff h.cutoff_one B U c hκ' hq
  have hg : |g ((U:ℝ)*q)| ≤ 4*kappa P := by
    have ht := abs_add_le (trig B c ((U:ℝ)*q)) (g ((U:ℝ)*q)-trig B c ((U:ℝ)*q))
    rw [show trig B c ((U:ℝ)*q) + (g ((U:ℝ)*q)-trig B c ((U:ℝ)*q)) = g ((U:ℝ)*q) by ring,
      abs_sub_comm (g _)] at ht
    linarith only [ht,hs,h.approximation ((U:ℝ)*q),hκ]
  have hmain : |dd₀ q| ≤ 5*C*kappa P := by
    refine (h.main_second q).trans ((mul_le_mul_of_nonneg_left
      (add_le_add hg (old_jet_le hp)) h.C_nonneg).trans_eq ?_)
    ring
  have hvar : |dd₀ u-dd₀ q| ≤ 2*C*kappa P := by
    have hvar := derivative_variation dd₀ ddd₀ h.main_third _ h.main_third_bound q (u-q)
    rw [show q+(u-q) = u by ring] at hvar
    have hn : 0 ≤ C*(P:ℝ)^(0.995:ℝ) := mul_nonneg h.C_nonneg (by positivity)
    refine hvar.trans ((mul_le_mul_of_nonneg_left hd hn).trans ?_)
    calc
      _ = (2*C)*(radius P*(P:ℝ)^(0.995:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (jet_loss_le hp) (mul_nonneg (by norm_num) h.C_nonneg)
  have hl : |dd u| ≤ |dd u-dd₀ u| + (|dd₀ u-dd₀ q|+|dd₀ q|) := by
    have ha := abs_add_le (dd u-dd₀ u) (dd₀ u)
    have hb := abs_add_le (dd₀ u-dd₀ q) (dd₀ q)
    rw [sub_add_cancel] at ha hb
    exact ha.trans (add_le_add (le_refl _) hb)
  calc
    _ ≤ C+(2*C*kappa P+5*C*kappa P) := hl.trans
      (add_le_add (h.correction_second u) (add_le_add hvar hmain))
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hκ h.C_nonneg]

theorem up_amp {P U B : ℕ} {C : ℝ} {c : ℤ → ℂ} {g χ dχ dd dd₀ ddd₀ : ℝ → ℝ}
    (h : UpperModel P U B C c g χ dχ dd dd₀ ddd₀) (hp : (1:ℝ) ≤ P) (x : ℝ) :
    |lowAmplitudeD dχ B U c (kappa P) x| ≤
      6*unitSlope*C^5*((P:ℝ)^(0.5:ℝ)*(P:ℝ)^(0.49886:ℝ)/kappa P) := by
  have hκ := zero_lt_one.trans_le (kappa_ge hp)
  have hp' := zero_lt_one.trans_le hp
  have hc := h.C_nonneg
  have hM : 0 ≤ (2*C)*(P:ℝ)^(0.495:ℝ) := mul_nonneg (mul_nonneg (by norm_num) h.C_nonneg) (by positivity)
  have h₁ := trig_derivative_bound hM h.polynomial_real (h.polynomial_bound hp) ((U:ℝ)*x)
  have hd_sq := pow_le_pow_left₀ (show 0 ≤ (B:ℝ)+1 by positivity) h.degree_bound 2
  have h₂ : |trigD B c ((U:ℝ)*x)| ≤ 6*unitSlope*C^3*(P:ℝ)^(0.49886:ℝ) := by
    refine h₁.trans ((mul_le_mul_of_nonneg_left hd_sq (show 0 ≤ 3*unitSlope*((2*C)*(P:ℝ)^(0.495:ℝ)) by
      unfold unitSlope; positivity)).trans_eq ?_)
    have he₁ : (0.00193:ℝ)*((2:ℕ):ℝ) = 0.00386 := by norm_num
    have he₂ : (0.495:ℝ)+0.00386 = 0.49886 := by norm_num
    rw [mul_pow, ← Real.rpow_natCast ((P:ℝ)^(0.00193:ℝ)) 2,
      ← Real.rpow_mul hp'.le (0.00193:ℝ) ((2:ℕ):ℝ),he₁]
    calc
      _ = 6*unitSlope*C^3*((P:ℝ)^(0.495:ℝ)*(P:ℝ)^(0.00386:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hp' 0.495 0.00386,he₂]
  unfold lowAmplitudeD
  rw [abs_neg,abs_mul,abs_div,abs_of_pos hκ, abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) U)]
  calc
    _ ≤ C*((6*unitSlope*C^3*(P:ℝ)^(0.49886:ℝ))*(C*(P:ℝ)^(0.5:ℝ))/kappa P) := by
      exact mul_le_mul (h.cutoff_deriv_bound _)
        (div_le_div_of_nonneg_right (mul_le_mul h₂ h.U_bound (Nat.cast_nonneg U)
          (show 0 ≤ 6*unitSlope*C^3*(P:ℝ)^(0.49886:ℝ) by unfold unitSlope; positivity)) hκ.le)
        (div_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) hκ.le) h.C_nonneg
    _ = _ := by ring

theorem upper_model_low_window {P U B L : ℕ} {C : ℝ} {c : ℤ → ℂ}
    {H d g χ dχ dd dd₀ ddd₀ : ℝ → ℝ}
    (h : UpperModel P U B C c g χ dχ dd dd₀ ddd₀) (hP : 0 < P)
    (hH : ∀ x, HasDerivAt H (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hHp : ∀ x, H (x+1) = H x+1) :
    (∑' j, ‖coefficient H (lowAmplitude χ B U c (kappa P)) L (row P 0 j)‖) ≤
      1+(1536+540*unitSlope*C^5+720*unitSlope*C)*(1+(L:ℝ)/kStar P)*residualScale P := by
  let p : ℝ := P
  let a := lowAmplitude χ B U c (kappa P)
  let A := 6*unitSlope*C^5*(p^(0.5:ℝ)*p^(0.49886:ℝ)/kappa P)
  let K := 8*C*kappa P
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hp' := zero_lt_one.trans_le hp
  have hκ := zero_lt_one.trans_le (kappa_ge hp)
  have hc := h.C_nonneg
  have hA : 0 ≤ A := by dsimp [A]; unfold unitSlope; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ha' : Continuous (lowAmplitudeD dχ B U c (kappa P)) := by
    have hg : Continuous (trig B c) := Complex.continuous_re.comp (poly_continuous _ _)
    have hu : Continuous (fun x : ℝ => (U:ℝ)*x) := continuous_const.mul continuous_id
    exact ((h.cutoff_continuous.comp ((hg.comp hu).div_const _)).mul
      (((trigD_continuous B c).comp hu).mul continuous_const |>.div_const _)).neg
  have ha : ∀ x, HasDerivAt a (lowAmplitudeD dχ B U c (kappa P) x) x :=
    lowAmplitude_deriv h.cutoff_deriv B U c (kappa P)
  have hs (x : ℝ) : |a x| ≤ 1 := by
    unfold a lowAmplitude
    have hy := h.cutoff_range (trig B c ((U:ℝ)*x)/kappa P)
    exact abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hcurv (u : ℝ) (hu : ∃ q ∈ tsupport a, |u-q| ≤ 2*radius P) :
      |dd u| ≤ K := up_curv h hp u hu
  have hdA (x : ℝ) : |lowAmplitudeD dχ B U c (kappa P) x| ≤ A := up_amp h hp x
  have hmain := (low_window hH hd ha ha' hHp (lowAmplitude_periodic χ B U c (kappa P))
    (L:=L) hP (spread_ge hp) hA hK hs hdA hcurv 0).2
  have hai : (∫ x in (0:ℝ)..1, |a x|) ≤ 1 := by
    have hab : Continuous a := continuous_iff_continuousAt.mpr fun z => (ha z).continuousAt
    have hi := intervalIntegral.integral_mono_on (μ:=volume)
      (a:=(0:ℝ)) (b:=1) zero_le_one (hab.abs.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun x _ => hs x)
    simpa using hi
  have hEs : radius P * A ≤ 6*unitSlope*C^5*residualScale P := by
    have hi := mul_le_mul_of_nonneg_left (derivative_product hp)
      (show 0 ≤ 6*unitSlope*C^5 by unfold unitSlope; positivity)
    dsimp [A,p]
    calc
      _ = (3*unitSlope*C^5*2)*(radius P*((P:ℝ)^ (0.5:ℝ)*(P:ℝ)^ (0.49886:ℝ)/kappa P)) := by ring
      _ ≤ _ := by simpa only [show (3:ℝ)*unitSlope*C^5*2 = 6*unitSlope*C^5 by ring] using hi
  have hEcurv : unitSlope*(L:ℝ)*radius P^2*K =
      8*unitSlope*C*((L:ℝ)/kStar P)*residualScale P := by
    dsimp [K]
    calc
      _ = (8*unitSlope*C*(L:ℝ))*(radius P^2*kappa P) := by ring
      _ = _ := by rw [upper_product hp']; ring
  have hE : (∑' j, ‖coefficient H a L (row P 0 j)‖) ≤
      1+1536*residualScale P + 90*(6*unitSlope*C^5*residualScale P +
        8*unitSlope*C*((L:ℝ)/kStar P)*residualScale P) := by
    refine hmain.trans ?_
    rw [spread_inverse hp']
    exact add_le_add (add_le_add hai le_rfl)
      (mul_le_mul_of_nonneg_left (add_le_add hEs hEcurv.le) (by norm_num))
  refine hE.trans ?_
  have hy : 0 ≤ (L:ℝ)/kStar P := div_nonneg (by positivity) (kStar_pos hp').le
  have hR : 0 ≤ residualScale P := by unfold residualScale; positivity
  have hU : 0 ≤ unitSlope := norm_nonneg _
  have hsum : 0 ≤ (1536+540*unitSlope*C^5)*((L:ℝ)/kStar P)*residualScale P := by positivity
  have hC' : 0 ≤ 720*unitSlope*C*residualScale P := by positivity
  nlinarith only [hsum,hC']

end KAM.III.Positive
