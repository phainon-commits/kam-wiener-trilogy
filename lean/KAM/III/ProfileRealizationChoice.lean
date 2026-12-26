import KAM.III.ProfileLogEval
import KAM.III.ProfileVariationDegree
import Mathlib.Analysis.Real.Pi.Bounds

/-! Finite profiles with the shift, cost, and degree needed for physical tests. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip Filter

theorem projected_log_witness :
    ∃ A E : ℝ, 0 ≤ A ∧ 0 ≤ E ∧ ∀ D : ℕ, 0 < D →
      ∃ p : Phase, p.cost ≤ A*(D:ℝ)^(s-1) ∧
        K-E*((D:ℝ)^3)⁻¹ ≤ B 1 p ∧
        ∀ j : ℤ, D < j.natAbs → p.seq j = 0 := by
  obtain ⟨u,hu,hK⟩ := dual_maximum
  have hW : 0 < W := (by norm_num : (0:ℝ)<6.85).trans_le peak_lower
  have hη : ‖u 1/(W:ℂ)‖ = 1 := by
    rw [norm_div,hu 1,Complex.norm_real,Real.norm_of_nonneg hW.le,← W,div_self hW.ne']
  refine ⟨3*argDecay,mass*argDecay^2,by positivity [argDecay_nonneg],
    mul_nonneg mass_nonneg (sq_nonneg _),fun D hD => ?_⟩
  let p := projectPhase D (logArgument u) (logArgument_real hu)
  refine ⟨p,projection_cost hD _ (logArgument_real hu) argDecay_nonneg (logArgument_decay hu),?_,?_⟩
  · rw [hK]
    exact projection_payoff hu (logArgument_mem hu) (logArgument_real hu) hη
      (aligned_logArgument hu (exp_logSeq (normalized_mem hu) (normalized_size hu))) hD
      argDecay_nonneg (logArgument_decay hu)
  · intro j hj
    change phaseProjection D (logArgument u) j=0
    rw [phaseProjection,if_neg (fun h => hj.not_ge h.2)]

theorem finite_test_profile {T : ℝ} (hT : 0 < T) :
    ∃ (b : ℤ) (p : Phase), C T = (1-2*Real.pi*p.cost/T)*B b p ∧
      p.cost ≤ T ∧ |(b:ℝ)| ≤ 2+T ∧ (1/2:ℝ) ≤ 1-2*Real.pi*p.cost/T ∧
      ∀ j : ℤ, p.seq j ≠ 0 → |(j:ℝ)| ≤ 1+T := by
  obtain ⟨b,p,hb,hp,hmax⟩ := profile_attained hT
  have hW : W ≤ objective T b p := hmax ▸ W_le_C hT.le
  have hpen' : 2*Real.pi*p.cost ≤ T :=
    (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mp hp |> fun h => by simpa only [mul_comm] using h
  have hpen : penalty T p.cost = 1-2*Real.pi*p.cost/T := max_eq_left (by
    have H : 2*Real.pi*p.cost/T ≤ 1 := (div_le_iff₀ hT).mpr (by simpa only [one_mul] using hpen')
    linarith)
  have hPi : 1 < Real.pi := (by norm_num : (1:ℝ) < 3).trans Real.pi_gt_three
  have hCost : p.cost ≤ T := hp.trans (div_le_self hT.le (by linarith : 1 ≤ 2*Real.pi))
  have hshift : |(b:ℝ)| ≤ 2+T := by
    have hB := Finset.mem_Icc.mp hb
    have hl := Int.ceil_lt_add_one (T/Real.pi)
    have hℓ : (limitShift T:ℝ) ≤ T+1 := hl.le.trans
      (add_le_add_left (div_le_self hT.le hPi.le) _)
    have hL : (1:ℝ)-(limitShift T:ℝ) ≤ b := by exact_mod_cast hB.1
    have hU : (b:ℝ) ≤ 1+(limitShift T:ℝ) := by exact_mod_cast hB.2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hB : W ≤ B b p := hW.trans ((mul_le_mul_of_nonneg_right
    (penalty_le_one hT p.cost_nonneg) (B_nonneg _ _)).trans_eq (one_mul _))
  have hMass : B b p ≤ 12 := (B_le_mass _ _).trans (mass_lt.le)
  have hPrice : 1/2 ≤ 1-2*Real.pi*p.cost/T := by
    have H : 0 ≤ 1-2*Real.pi*p.cost/T := hpen ▸ penalty_nonneg _ _
    rw [objective,hpen] at hW
    have hh := mul_le_mul_of_nonneg_left hMass H
    linarith only [hW,hh,peak_lower]
  refine ⟨b,p,by simpa only [objective,hpen] using hmax,hCost,hshift,hPrice,?_⟩
  intro j hj
  by_cases h : |(j:ℝ)| ≤ 1
  · exact h.trans (by linarith)
  have hs : 1 ≤ s := by norm_num [s,r]
  have hpow : |(j:ℝ)| ≤ |(j:ℝ)| ^s := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hs
  have hden : T*mass/(2*Real.pi*W) ≤ T := by
    apply (div_le_iff₀ (by positivity [peak_lower] : 0 < 2*Real.pi*W)).mpr
    apply mul_le_mul_of_nonneg_left _ hT.le
    have hpπ : 1 ≤ Real.pi := hPi.le
    have hpW : (6.85:ℝ) ≤ W := peak_lower
    have H := mul_le_mul hpπ hpW (by norm_num : (0:ℝ)≤6.85) Real.pi_pos.le
    linarith only [mass_lt,H]
  have hWeight : KAM.I.Wiener.weight s j ≤ T := (optimizer_degree_coarse hT b p hmax j hj).trans hden
  unfold KAM.I.Wiener.weight at hWeight
  rw [max_eq_right (le_of_not_ge h)] at hWeight
  exact (hpow.trans hWeight).trans (by linarith)

theorem test_profile_eventually :
    ∃ A E : ℝ, 0 < A ∧ 0 ≤ E ∧
      ∀ᶠ P : ℝ in Filter.atTop, ∀ T, 0 < T →
      ∃ (b : ℤ) (p : Phase), |(b:ℝ)| ≤ A*P^(0.0001:ℝ) ∧
        p.cost ≤ A*P^(0.0001:ℝ) ∧
        (∀ j : ℤ, p.seq j ≠ 0 → |(j:ℝ)| ≤ A*P^(0.0001:ℝ)) ∧
        (1/2:ℝ) ≤ 1-2*Real.pi*p.cost/T ∧
        C T-E*P^(-0.00003:ℝ) ≤ (1-2*Real.pi*p.cost/T)*B b p := by
  obtain ⟨A,E,hA,hE,hproj⟩ := projected_log_witness
  let B₀ := A*2^(s-1)
  let M := 2*Real.pi*B₀
  have hB₀ : 0 ≤ B₀ := by unfold B₀; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨3+B₀,E+12*M,by positivity,by positivity,?_⟩
  have hlate := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.0000399)).eventually
    (Filter.eventually_ge_atTop (2*M))
  filter_upwards [Filter.eventually_ge_atTop (1:ℝ),hlate] with P hP hl
  intro T hT
  have hp := zero_lt_one.trans_le hP
  have hPbig : 1 ≤ P^(0.0001:ℝ) := Real.one_le_rpow hP (by norm_num)
  have hPsmall : 1 ≤ P^(0.00001:ℝ) := Real.one_le_rpow hP (by norm_num)
  have hK := C_le_K hT
  by_cases hsmall : T ≤ P^(0.0001:ℝ)
  · obtain ⟨b,p,heq,hcp,hb,hpen,hdeg⟩ := finite_test_profile hT
    have hB : 3*P^(0.0001:ℝ) ≤ (3+B₀)*P^(0.0001:ℝ) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB₀) (by positivity)
    exact ⟨b,p,(hb.trans (by linarith)).trans hB,(hcp.trans (by linarith)).trans hB,
      fun j hj => (hdeg j hj).trans ((by linarith : 1+T ≤ 3*P^(0.0001:ℝ)).trans hB),hpen,
      by rw [← heq]; exact sub_le_self _ (by positivity)⟩
  · let D := ⌈P^(0.00001:ℝ)⌉₊
    have hDl : P^(0.00001:ℝ) ≤ (D:ℝ) := Nat.le_ceil _
    have hDu : (D:ℝ) ≤ 2*P^(0.00001:ℝ) := by
      have H := Nat.ceil_lt_add_one (show 0 ≤ P^(0.00001:ℝ) by positivity)
      change (D:ℝ) < P^(0.00001:ℝ)+1 at H
      linarith only [H,hPsmall]
    have hD' : 0 < (D:ℝ) := (by positivity : 0 < P^(0.00001:ℝ)).trans_le hDl
    obtain ⟨p,hc,hpay,hdeg⟩ := hproj D (Nat.cast_pos.mp hD')
    have hCost : p.cost ≤ B₀*P^(0.0000601:ℝ) := by
      refine (hc.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD'.le hDu
        (by norm_num [s,r])) hA)).trans_eq ?_
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity),← Real.rpow_mul hp.le]
      unfold B₀
      rw [show (0.00001:ℝ)*(s-1)=0.0000601 by norm_num [s,r]]
      ring
    have hLoss : 2*Real.pi*p.cost/T ≤ M*P^(-0.0000399:ℝ) := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCost
        (by positivity : 0 ≤ 2*Real.pi)) hT.le).trans ?_
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < P^(0.0001:ℝ))
        (le_of_not_ge hsmall)).trans_eq ?_
      unfold M
      calc
        _ = (2*Real.pi*B₀)*(P^(0.0000601:ℝ)/P^(0.0001:ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_sub hp]; norm_num
    have hPrice : (1/2:ℝ) ≤ 1-2*Real.pi*p.cost/T := by
      have hR := Real.rpow_pos_of_pos hp (0.0000399:ℝ)
      have HH := (div_le_iff₀ hR).mpr (show M ≤ (1/2:ℝ)*P^(0.0000399:ℝ) by linarith [hl])
      rw [div_eq_mul_inv,← Real.rpow_neg hp.le] at HH
      linarith only [hLoss,HH]
    have hInv : ((D:ℝ)^3)⁻¹ ≤ P^(-0.00003:ℝ) := by
      have HH := inv_anti₀ (pow_pos (Real.rpow_pos_of_pos hp (0.00001:ℝ)) 3)
        (pow_le_pow_left₀ (by positivity) hDl 3)
      refine HH.trans_eq ?_
      rw [← Real.rpow_natCast (P^(0.00001:ℝ)) 3,← Real.rpow_mul hp.le,← Real.rpow_neg hp.le]
      norm_num
    have hExp : P^(-0.0000399:ℝ) ≤ P^(-0.00003:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
    have hL : 2*Real.pi*p.cost/T*B 1 p ≤ 12*M*P^(-0.00003:ℝ) := by
      have H₁ := mul_le_mul_of_nonneg_left hExp hM
      have H := mul_le_mul (hLoss.trans H₁) ((B_le_mass _ _).trans mass_lt.le)
        (B_nonneg _ _) (by positivity : 0 ≤ M*P^(-0.00003:ℝ))
      exact H.trans_eq (by ring)
    have hErr := mul_le_mul_of_nonneg_left hInv hE
    refine ⟨1,p,?_,?_,?_,hPrice,?_⟩
    · rw [Int.cast_one,abs_one]
      nlinarith only [hB₀,hPbig,mul_nonneg hB₀ (zero_le_one.trans hPbig)]
    · exact hCost.trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hP (by norm_num)) hB₀).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)))
    · intro j hj
      have H : j.natAbs ≤ D := le_of_not_gt (fun h => hj (hdeg j h))
      have H₁ : |(j:ℝ)| ≤ (D:ℝ) := by rw [← Int.cast_abs,Int.abs_eq_natAbs]; exact_mod_cast H
      exact (((H₁.trans hDu).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hP (by norm_num)) (by norm_num))).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    · nlinarith only [hpay,hErr,hL,hK]

end KAM.III.Profile
