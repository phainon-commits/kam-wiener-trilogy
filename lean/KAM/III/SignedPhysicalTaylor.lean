import KAM.III.SignedCurvature
import KAM.III.SignedPhysicalReturns

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Set Polynomial

def rotatedTaylorCost₀ := 8*rotationHighConstant+32*curvatureCost₁+1
def rotatedTaylorCost₁ := 8*rotationHighConstant+32*curvatureCost₂+128

theorem signed_physical_taylor {ω C : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (z : Ledger.Point) (hz : Ledger.Domain z)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    {δ θ d : ℝ} (hd : 0 < d) (hδ : d*(h.P (j+1):ℝ)^(-(0.5:ℝ)) ≤ δ)
    (ℓ k : ℤ) (hl : |(ℓ:ℝ)| ≤ 8*(h.P (j+1):ℝ)^z.returnExp)
    (hθ : |θ-((ℓ:ℝ)*ω-k)| ≤ 16*(h.P (j+1):ℝ)^(z.returnExp-1.5))
    (x₀ : ℝ) :
    let P := (h.P (j+1):ℝ)
    let R := P^z.taylorExp
    let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
    ∃ degree : ℕ, ∃ T : ℝ[X], T.natDegree ≤ degree ∧
      (degree:ℝ) ≤ 1+(Real.log (max 1 (4/d))+2*Real.log P)/Real.log 2 ∧
      ∀ x, |x-x₀| ≤ 1/(128*R) →
        |signedDifference θ (chordLog u δ) x-T.eval x| ≤ rotatedTaylorCost₀*P^(-z.betaExp) ∧
        |signedDifference θ (chordCurvature u δ) x-T.derivative.eval x| ≤
          rotatedTaylorCost₁*P^(z.taylorExp-z.betaExp) := by
  let P := (h.P (j+1):ℝ)
  let R := P^z.taylorExp
  let N := ⌊R⌋₊
  let H := ⌊P^(0.49999:ℝ)⌋₊
  let ρ := (1/32:ℝ)/N
  let U := axisPrefix ω f H
  let V := axisPrefix ω f N
  let M := max 1 (4/d)
  have hb := Ledger.signed_bounds hz
  have hz' := Ledger.all_bounds hz
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hp := zero_lt_one.trans_le hP
  have hpR := pow_pos_of_large hP z.taylorExp
  have hβ : z.betaExp ≤ 0.549 := by unfold Ledger.Point.betaExp; linarith [hz'.beta.2]
  have hδp := hδ
  change d*P^(-(0.5:ℝ)) ≤ δ at hδp
  have hδ' : 0 < δ := (mul_pos hd (pow_pos_of_large hP _)).trans_le hδp
  have hR : P^(0.27:ℝ) ≤ R := pow_order hP hb.taylor_lo.le
  have hN₀ : 0 < N := Nat.floor_pos.mpr (Real.one_le_rpow hP (by linarith [hb.taylor_lo]))
  have hN : R ≤ (N:ℝ)+1 := (Nat.lt_floor_add_one R).le
  have hNH : N ≤ H := Nat.floor_mono (pow_order hP (by linarith [hb.taylor_hi]))
  have hH₀ := hN₀.trans_le hNH
  have hH : (H:ℝ) ≤ P^(0.49999:ℝ) := Nat.floor_le (pow_pos_of_large hP _).le
  have hRN : (N:ℝ) ≤ R := Nat.floor_le hpR.le
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hUρ : 0 < (1/32:ℝ)/H := by positivity
  have hU := Relative.prefix_solution reg hw hf hH₀
  have hV := Relative.prefix_solution reg hw hf hN₀
  have hCU := signed_curvature_lipschitz h reg j hf hf₁ hH₀ hH
  have hCV := signed_curvature_lipschitz h reg j hf hf₁ hN₀ ((Nat.cast_le.mpr hNH).trans hH)
  have hL₀ (x y : ℝ) : |(logCurvature U x-logCurvature V x)-(logCurvature U y-logCurvature V y)| ≤
      (2*curvatureCost₁*P^(0.14:ℝ))*|x-y| := by
    rw [show (logCurvature U x-logCurvature V x)-(logCurvature U y-logCurvature V y)=
      (logCurvature U x-logCurvature U y)-(logCurvature V x-logCurvature V y) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hCU.1 x y) (hCV.1 x y)).trans_eq (by ring))
  have hL₁ (x y : ℝ) :
      |deriv (fun t => logCurvature U t-logCurvature V t) x-
        deriv (fun t => logCurvature U t-logCurvature V t) y| ≤
        (2*curvatureCost₂*P^(0.496:ℝ))*|x-y| := by
    have hd (t : ℝ) : deriv (fun t => logCurvature U t-logCurvature V t) t =
        deriv (logCurvature U) t-deriv (logCurvature V) t :=
      deriv_sub (physical_curvature_hasDeriv hU hUρ t).differentiableAt
        (physical_curvature_hasDeriv hV hρ t).differentiableAt
    rw [hd,hd,show deriv (logCurvature U) x-deriv (logCurvature V) x-
        (deriv (logCurvature U) y-deriv (logCurvature V) y) =
      (deriv (logCurvature U) x-deriv (logCurvature U) y)-
        (deriv (logCurvature V) x-deriv (logCurvature V) y) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hCU.2 x y) (hCV.2 x y)).trans_eq (by ring))
  obtain ⟨degree,hdeg,hdeg'⟩ := exists_logarithmic_degree hP (le_max_left 1 (4/d))
    (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨T,hT,hApprox⟩ := signed_chord_taylor h reg j hR hN hN₀ hH hNH hf hsmall hδ' ℓ k hL₀ hL₁ degree x₀
  refine ⟨degree,T,hT,hdeg',?_⟩
  intro x hx
  have hwidth : 1/(128*R) ≤ ρ/4 := by
    dsimp [ρ]
    rw [div_div]
    have he : (1 / 32:ℝ) / ((N:ℝ)*4)=1/(128*(N:ℝ)) := by ring
    rw [he]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hRN (by norm_num))
  obtain ⟨h₀,h₁⟩ := hApprox x (hx.trans hwidth)
  have hC₀ : 0 ≤ curvatureCost₁ := by
    have := Slow.constant_pos 2
    have := Slow.constant_pos 3
    unfold curvatureCost₁
    positivity
  have hC₁ : 0 ≤ curvatureCost₂ := by
    have := Slow.constant_pos 2
    have := Slow.constant_pos 3
    have := Slow.constant_pos 4
    unfold curvatureCost₂
    positivity
  have hF₀ : 0 ≤ rotationHighConstant := by
    have hL : 0 ≤ slowInverseConstant := by
      unfold slowInverseConstant
      have H := prefixSingleFactor_pos (show (0:ℝ) ≤ 100002 by norm_num) (show (0:ℝ) < 1/128 by norm_num)
      positivity
    unfold rotationHighConstant rotationSourceConstant rotationVelocityConstant rotationEdgeConstant
      rotationCurvatureConstant scaledCurvatureBound
    positivity
  have hPow₀ : z.returnExp+z.taylorExp*(3-r) = -z.betaExp := by
    norm_num [r]
    linarith [z.taylor_balance]
  have hPow₁ : z.returnExp+z.taylorExp*(4-r) = z.taylorExp-z.betaExp := by
    norm_num [r]
    linarith [z.taylor_balance]
  have hLag (s e : ℝ) (he : z.returnExp+z.taylorExp*s=e) :
      |(ℓ:ℝ)| *rotationHighConstant*‖f‖*R^s ≤ 8*rotationHighConstant*P^e := by
    have H := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hl hF₀) hf₁ (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (pow_pos_of_large hP _).le) hF₀))
      (Real.rpow_pos_of_pos hpR s).le
    refine H.trans_eq ?_
    rw [← Real.rpow_mul hp.le,mul_one,show 8*P^z.returnExp*rotationHighConstant*P^(z.taylorExp*s) =
      8*rotationHighConstant*(P^z.returnExp*P^(z.taylorExp*s)) by ring,← Real.rpow_add hp,he]
  have hAngle (b K e : ℝ) (hK : 0 ≤ K) (he : b+(z.returnExp-1.5) ≤ e) :
      (2*K*P^b)*|θ-((ℓ:ℝ)*ω-k)| ≤ 32*K*P^e := by
    calc
      _ ≤ (2*K*P^b)*(16*P^(z.returnExp-1.5)) :=
        mul_le_mul_of_nonneg_left hθ (by positivity)
      _ = 32*K*P^(b+(z.returnExp-1.5)) := by
        rw [show (2*K*P^b)*(16*P^(z.returnExp-1.5))=32*K*(P^b*P^(z.returnExp-1.5)) by ring,
          ← Real.rpow_add hp]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_order hP he) (by positivity)
  have hδi : 4/δ ≤ M*P^(0.5:ℝ) := by
    calc
      _ ≤ 4/(d*P^(-(0.5:ℝ))) := div_le_div_of_nonneg_left (by norm_num)
        (mul_pos hd (pow_pos_of_large hP _)) hδp
      _ = (4/d)*P^(0.5:ℝ) := by
        rw [Real.rpow_neg hp.le]
        field_simp [hd.ne',(pow_pos_of_large hP (0.5:ℝ)).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos_of_large hP _).le
  have hGeom : (1/2:ℝ)^degree*(4/δ) ≤ P^(-z.betaExp) := by
    have HP := Real.rpow_pos_of_pos hp (2:ℝ)
    have hGeo : (1/2:ℝ)^degree*(M*P^(2:ℝ)) ≤ 1 := by
      simpa only [Real.rpow_two] using hdeg
    refine (mul_le_mul_of_nonneg_left hδi (by positivity)).trans ?_
    have H := mul_le_mul_of_nonneg_right hGeo (pow_pos_of_large hP (-(1.5:ℝ))).le
    have heq : (1/2:ℝ)^degree*(M*P^(2:ℝ))*P^(-(1.5:ℝ)) =
         (1/2:ℝ)^degree*(M*P^(0.5:ℝ)) := by
      rw [mul_assoc,mul_assoc M,← Real.rpow_add hp]
      norm_num
    rw [heq,one_mul] at H
    exact H.trans (pow_order hP (by linarith))
  have hGeom' : (4/ρ)*(1/2:ℝ)^degree*(4/δ) ≤ 128*P^(z.taylorExp-z.betaExp) := by
    have hρN : 4/ρ = 128*(N:ℝ) := by dsimp [ρ]; field_simp [Nat.cast_ne_zero.mpr hN₀.ne']; ring
    rw [mul_assoc,hρN]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hRN (by norm_num)) hGeom (by positivity)
      (by positivity)).trans_eq ?_
    dsimp [R]
    rw [mul_assoc,← Real.rpow_add hp]
    congr 2
  have HH₀ := hLag (3-r) (-z.betaExp) hPow₀
  have HH₁ := hLag (4-r) (z.taylorExp-z.betaExp) hPow₁
  have HA₀ := hAngle 0.14 curvatureCost₁ (-z.betaExp) hC₀ (by linarith [hb.angle_zero])
  have HA₁ := hAngle 0.496 curvatureCost₂ (z.taylorExp-z.betaExp) hC₁ (by linarith [hb.angle_one])
  exact ⟨h₀.trans ((add_le_add (add_le_add HH₀ HA₀) hGeom).trans_eq (by unfold rotatedTaylorCost₀; ring)),
    h₁.trans ((add_le_add (add_le_add HH₁ HA₁) hGeom').trans_eq (by unfold rotatedTaylorCost₁; ring))⟩

end KAM.III
