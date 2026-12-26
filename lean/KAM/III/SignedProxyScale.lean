import KAM.III.SignedPhysicalProxy

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Set

def proxyLowerSpeed (Λ B θ : ℝ) := Real.exp (-1)*(1/16)*(Λ*(|B|^3*|θ|))
def proxyUpperSpeed (Λ B θ M : ℝ) := (4*Real.exp 1*M+Real.exp (-1)*(1/16))*(Λ*(|B|^3*|θ|))

theorem physical_phase_deriv {ω ρ : ℝ} {F u : Strip.Seq} (h : Solution ω ρ F u) (hρ : 0 < ρ)
    {U L δ B θ X₀ t : ℝ} (hU : 0 < U) (hδ : 0 < δ) :
    let x := t/U+X₀
    let Λ := L*δ/U
    let A := physicalSlope u
    let b := chordLog u δ
    HasDerivAt (fun n => signedDifference θ (signedPhase L δ (Shell.realLift u) (Shell.realLift u)) (n/U+X₀))
      (signedProxy Λ δ B θ A b x+Λ*signedDifference θ A x*(chordExp δ (b x)-chordExp δ B)) t := by
  have hf (x : ℝ) : HasDerivAt (Shell.realLift u) (physicalSlope u x) x :=
    Shell.axis_lift_deriv (shrink_solution h hρ.le) x
  have ha (x : ℝ) : 0 < physicalSlope u x := by linarith [physicalSlope_ge h hρ.le x]
  exact signed_phase_proxy hU.ne' hδ.ne' hf hf ha ha

theorem physical_phase_proxy_speed_budgets {P U M Λ θ B : ℝ} {z : Ledger.Point}
    (hz : Ledger.Domain z) {ζ : ℝ} (hζ₀ : 0 ≤ ζ) (hζ : ζ ≤ z.massExp)
    (hP : 1 ≤ P) (hU : 0 < U) (hmesh : P^(0.5:ℝ) ≤ 2*U)
    (hM : 2 ≤ M) (he : Real.exp 1 ≤ M)
    (hΛ : P^z.loExp/M ≤ Λ) (hΛ' : Λ ≤ M*P^z.hiExp)
    (hB : P^z.sExp/M ≤ |B|) (hB' : |B| ≤ M*P^z.sExp)
    (hθ : P^(-z.widthExp-ζ)/M ≤ |θ|) (hθ' : |θ| ≤ M*P^(-z.widthExp-ζ)) :
    let V := proxyLowerSpeed Λ B θ
    let W := proxyUpperSpeed Λ B θ M
    let C := 32*M^8
    0 < V ∧ 0 ≤ W ∧ P^(z.taylorExp+0.110)/C ≤ V ∧ W ≤ C*V ∧
      W/U ≤ C*P^(-4*z.shiftExp-0.00035) := by
  let V := proxyLowerSpeed Λ B θ
  let W := proxyUpperSpeed Λ B θ M
  let C := 32*M^8
  have hp := zero_lt_one.trans_le hP
  have hM' : 0 < M := by linarith
  have hM₁ : 1 ≤ M := by linarith
  have hΛ₀ := (div_pos (pow_pos_of_large hP _) hM').trans_le hΛ
  have hB₀ := (div_pos (pow_pos_of_large hP _) hM').trans_le hB
  have hθ₀ := (div_pos (pow_pos_of_large hP _) hM').trans_le hθ
  have hV₀ : 0 < V := by unfold V proxyLowerSpeed; positivity
  have hW₀ : 0 ≤ W := by unfold W proxyUpperSpeed; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hM₃ : 1 ≤ M^3 := one_le_pow₀ hM₁
  have hM₅ : 1 ≤ M^5 := one_le_pow₀ hM₁
  have hM₈ : 1 ≤ M^8 := one_le_pow₀ hM₁
  have heinv : 1/M ≤ Real.exp (-1) := by
    rw [one_div,Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) he
  have he₀ : Real.exp (-1) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (by norm_num : (-1:ℝ) ≤ 0)
  have hb := Ledger.signed_bounds hz
  have Slo : P^(z.loExp+3*z.sExp-z.widthExp-ζ)/M^5 ≤ Λ*(|B|^3*|θ|) := by
    have H := mul_le_mul hΛ (mul_le_mul (pow_le_pow_left₀ (by positivity : 0 ≤ P^z.sExp/M) hB 3)
      hθ (by positivity) (by positivity)) (by positivity) hΛ₀.le
    rw [div_pow,← mul_div_mul_comm,← mul_div_mul_comm,
      show (P^z.sExp)^3=P^(3*z.sExp) by rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]; norm_num; ring,
      ← Real.rpow_add hp,← Real.rpow_add hp] at H
    have hs : z.loExp+(3*z.sExp+(-z.widthExp-ζ))=z.loExp+3*z.sExp-z.widthExp-ζ := by ring
    rw [hs,show M*(M^3*M)=M^5 by ring] at H
    exact H
  have Shi : Λ*(|B|^3*|θ|) ≤ M^5*P^(z.hiExp+3*z.sExp-z.widthExp-ζ) := by
    have H := mul_le_mul hΛ' (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hB' 3) hθ'
      (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
    rw [mul_pow,show (P^z.sExp)^3=P^(3*z.sExp) by rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]; norm_num; ring] at H
    refine H.trans_eq ?_
    rw [show (M*P^z.hiExp)*((M^3*P^(3*z.sExp))*(M*P^(-z.widthExp-ζ))) =
      M^5*(P^z.hiExp*(P^(3*z.sExp)*P^(-z.widthExp-ζ))) by ring,
      ← Real.rpow_add hp,← Real.rpow_add hp]
    congr 2
    ring
  refine ⟨hV₀,hW₀,?_,?_,?_⟩
  · have H := mul_le_mul (mul_le_mul_of_nonneg_right heinv (by norm_num : (0:ℝ) ≤ 1/16))
      Slo (by positivity) (by positivity)
    refine le_trans ?_ H
    calc
      _ ≤ P^(z.loExp+3*z.sExp-z.widthExp-ζ)/C := by
        exact div_le_div_of_nonneg_right (pow_order hP (hb.speed_margin ζ hζ).le) hC.le
      _ ≤ P^(z.loExp+3*z.sExp-z.widthExp-ζ)/(16*M^6) := by
        apply div_le_div_of_nonneg_left (pow_pos_of_large hP _).le (by positivity)
        dsimp [C]
        have H := pow_le_pow_right₀ hM₁ (by norm_num : (6:ℕ) ≤ 8)
        nlinarith only [H,pow_nonneg hM'.le 6]
      _ = _ := by field_simp [hM'.ne']
  · dsimp [V,W,proxyLowerSpeed,proxyUpperSpeed]
    change _ ≤ C*((Real.exp (-1)*(1/16))*(Λ*(|B|^3*|θ|)))
    rw [← mul_assoc C]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have H₁ : 4*Real.exp 1*M+Real.exp (-1)*(1/16) ≤ 5*M^2 := by
      nlinarith [mul_le_mul_of_nonneg_right he hM'.le]
    have H₂ : 5*M^2 ≤ 2*M^7 := by
      have H : M^2*2^5 ≤ M^2*M^5 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hM 5) (sq_nonneg M)
      rw [← pow_add] at H
      norm_num at H
      nlinarith only [H,sq_nonneg M]
    have H₃ : (2*M^7) ≤ C*(Real.exp (-1)*(1/16)) := by
      have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right heinv (by norm_num : (0:ℝ)≤1/16)) hC.le
      refine le_trans (le_of_eq ?_) H
      dsimp [C]
      field_simp [hM'.ne']
      norm_num
    exact H₁.trans (H₂.trans H₃)
  · have hw : W ≤ 5*M^7*P^(z.hiExp+3*z.sExp-z.widthExp-ζ) := by
      have H₁ : 4*Real.exp 1*M+Real.exp (-1)*(1/16) ≤ 5*M^2 := by
        nlinarith [mul_le_mul_of_nonneg_right he hM'.le]
      exact (mul_le_mul H₁ Shi (by positivity) (by positivity)).trans_eq (by ring)
    refine (div_le_div_of_nonneg_right hw hU.le).trans ?_
    have hUi : 1/U ≤ 2*P^(-(0.5:ℝ)) := by
      rw [Real.rpow_neg hp.le,← div_eq_mul_inv]
      exact (div_le_div_iff₀ hU (pow_pos_of_large hP _)).mpr (by linarith)
    rw [div_eq_mul_inv]
    have hh := mul_le_mul_of_nonneg_left hUi
      (show 0 ≤ 5*M^7*P^(z.hiExp+3*z.sExp-z.widthExp-ζ) by positivity)
    rw [one_div] at hh
    refine hh.trans ?_
    rw [show 5*M^7*P^(z.hiExp+3*z.sExp-z.widthExp-ζ)*(2*P^(-(0.5:ℝ))) =
      (10*M^7)*(P^(z.hiExp+3*z.sExp-z.widthExp-ζ)*P^(-(0.5:ℝ))) by ring,← Real.rpow_add hp]
    apply mul_le_mul _ (pow_order hP _) (pow_pos_of_large hP _).le hC.le
    · dsimp [C]
      nlinarith only [pow_le_pow_right₀ hM₁ (by norm_num : (7:ℕ)≤8),pow_nonneg hM'.le 7]
    · linarith [z.proxy_upper hζ₀]

end KAM.III
