import KAM.Supplement.AngleSigned
import KAM.III.SignedPhysicalTaylor
import KAM.III.SignedPair
import KAM.III.SignedFinePair
import KAM.III.SignedFineOne
import KAM.III.SignedFinePhysical

/-! Physical signed-cell comparison with the fine oscillatory tests. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Set Polynomial

theorem signed_physical_taylorR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ) (z : Ledger.Point) (hz : Ledger.Domain z)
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
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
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
  have hU := Relative.prefix_solutionR reg hw hf hH₀
  have hV := Relative.prefix_solutionR reg hw hf hN₀
  have hCU := signed_curvature_lipschitzR h reg j hf hf₁ hH₀ hH
  have hCV := signed_curvature_lipschitzR h reg j hf hf₁ hN₀ ((Nat.cast_le.mpr hNH).trans hH)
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
  obtain ⟨T,hT,hApprox⟩ := signed_chord_taylorR h reg j hR hN hN₀ hH hNH hf hsmall hδ' ℓ k hL₀ hL₁ degree x₀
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

namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Finset Set

set_option maxHeartbeats 600000 in
theorem physical_signed_pairR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ) (z : Ledger.Point) (hz : Ledger.Domain z)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    {l r X₀ M δ B θ L : ℝ} {d : ℕ} {i₀ i₁ : ℤ} {A w : ℝ → ℝ}
    (hlr : l ≤ r) (hD : 1 ≤ d) (hD' : d < ⌊(h.P (j+1):ℝ)^z.massExp⌋₊)
    (hM : 2 ≤ M) (he : Real.exp 1 ≤ M) (hM₀ : curvatureCost₀ ≤ M) (hM₁ : curvatureCost₁ ≤ M)
    (hT₀ : rotatedTaylorCost₀ ≤ M/8) (hT₁ : rotatedTaylorCost₁ ≤ M/8)
    (hBig : 128*M^10 ≤ (h.P (j+1):ℝ)^(0.0001:ℝ))
    (hδmin : 1/2*(h.P (j+1):ℝ)^(-(0.5:ℝ)) ≤ δ)
    (hδmax : δ ≤ M*(h.P (j+1):ℝ)^(z.mu/100000-0.5))
    (hB : (h.P (j+1):ℝ)^z.sExp/M ≤ |B|) (hB' : |B| ≤ M*(h.P (j+1):ℝ)^z.sExp)
    (hθ : ((d:ℝ)/(h.P (j+1):ℝ)^(z.widthExp+z.massExp))/M ≤ |θ|)
    (hθ' : |θ| ≤ M*((d:ℝ)/(h.P (j+1):ℝ)^(z.widthExp+z.massExp)))
    (hΛ : (h.P (j+1):ℝ)^z.loExp/M ≤ L*δ/(h.U (j+1):ℝ))
    (hΛ' : L*δ/(h.U (j+1):ℝ) ≤ M*(h.P (j+1):ℝ)^z.hiExp)
    (ℓ k : ℤ) (hl : |(ℓ:ℝ)| ≤ 8*(h.P (j+1):ℝ)^z.returnExp)
    (hangle : |θ-((ℓ:ℝ)*ω-k)| ≤ 16*(h.P (j+1):ℝ)^(z.returnExp-1.5))
    (hgrid : ∀ i ∈ Finset.Icc i₀ i₁, (i:ℝ)/(h.U (j+1):ℝ)+X₀ ∈ Icc l r)
    (hA : ∀ t ∈ Icc l r, |A t| ≤ 1)
    (hOne : ∀ x ∈ Icc l r, A x ≠ 0 → w x=1)
    (hcoarse : let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      ∀ x ∈ Icc l r, ∀ y ∈ Icc (min x (x+θ)) (max x (x+θ)), |logCurvature u y-B| ≤ |B|/2)
    (hFine : let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      ∀ x ∈ Icc l r, w x ≠ 0 → |chordLog u δ x-B| ≤ M*(h.P (j+1):ℝ)^(-z.betaExp))
    (hFinePair : let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      ∀ x ∈ Icc l r, A x ≠ 0 →
        |signedDifference θ (chordLog u δ) x| ≤ (M/8)*(h.P (j+1):ℝ)^(-z.betaExp))
    {Av Wv : ℝ} (hAv : 0 ≤ Av) (hWv : 0 ≤ Wv)
    (hVa : ∀ (n : ℕ) (v : ℕ → ℝ), Monotone v → (∀ t, v t ∈ Icc l r) →
      partitionVariation A n v ≤ Av)
    (hVw : ∀ (n : ℕ) (v : ℕ → ℝ), Monotone v → (∀ t, v t ∈ Icc l r) →
      partitionVariation w n v ≤ Wv)
    (hVar :
      let P := (h.P (j+1):ℝ)
      Av+2*Wv ≤ M*(r-l+P^(-z.countExp))*P^z.chiExp*P^(0.00001:ℝ)) :
    let P := (h.P (j+1):ℝ)
    let U := (h.U (j+1):ℝ)
    let H := r-l+P^(-z.countExp)
    let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
    let phase := fun n : ℝ => signedDifference θ (signedPhase L δ (Shell.realLift u) (Shell.realLift u))
      (n/U+X₀)
    ‖∑ n ∈ Finset.Icc i₀ i₁, (A ((n:ℝ)/U+X₀):ℂ)*signedWave (phase n)‖/U ≤
      signedPairConstant M*H*P^(0.00001:ℝ)/(d:ℝ) := by
  classical
  let P := (h.P (j+1):ℝ)
  let U := (h.U (j+1):ℝ)
  let H := r-l+P^(-z.countExp)
  let N := ⌊P^(0.49999:ℝ)⌋₊
  let u := axisPrefix ω f N
  let R := P^z.taylorExp
  let η := P^(-z.betaExp)
  let Λ := L*δ/U
  let C := signedPairBudgetConstant M
  let F := fun n : ℝ => signedDifference θ (signedPhase L δ (Shell.realLift u) (Shell.realLift u)) (n/U+X₀)
  let G := signedProxy Λ δ B θ (physicalSlope u) (chordLog u δ)
  let V := proxyLowerSpeed Λ B θ
  let W := proxyUpperSpeed Λ B θ M
  let E := (4*M^5)*P^(-2*z.shiftExp-0.00035)
  let e := KAM.II.Packet.unitSlope*(E+W/U)
  let grid := fun n : ℤ => (n:ℝ)/U+X₀
  let a := fun n : ℤ => (A (grid n):ℂ)*signedWave (F n)
  let width := 128*R
  let T := M/2*η
  let D := M/2*η*R*(d:ℝ)
  let E₀ := rotatedTaylorCost₀*η
  let E₁ := rotatedTaylorCost₁*P^(z.taylorExp-z.betaExp)
  let degree := ⌊1+(Real.log 8+2*Real.log P)/Real.log 2⌋₊
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hp := zero_lt_one.trans_le hP
  have hU : 0 < U := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hmesh := (h.U_square_comparisonR (j+1)).2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hM' : 0 < M := by linarith
  have hη : 0 < η := pow_pos_of_large hP _
  have hR : 0 < R := pow_pos_of_large hP _
  have hwidth : 0 < width := by dsimp [width]; positivity
  have hδ : 0 < δ := (mul_pos (by norm_num) (pow_pos_of_large hP _)).trans_le hδmin
  have hΛ₀ : 0 < Λ := (div_pos (pow_pos_of_large hP _) hM').trans_le hΛ
  have hB₀ : B ≠ 0 := abs_pos.mp ((div_pos (pow_pos_of_large hP _) hM').trans_le hB)
  have hN : 0 < N := Nat.floor_pos.mpr (Real.one_le_rpow hP (by norm_num))
  have hu := Relative.prefix_solutionR reg hw hf hN
  change Solution ω ((1/32:ℝ)/N) _ u at hu
  have hρ : 0 < (1/32:ℝ)/N := by positivity
  have hm := (Ledger.signed_bounds hz).mass_pos.le
  have hDreal : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr hD
  have hdP : (d:ℝ) ≤ P^z.massExp := (Nat.cast_le.mpr hD'.le).trans (Nat.floor_le (pow_pos_of_large hP _).le)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hDer : 0 < D := by dsimp [D]; positivity
  have hpart (t : ℝ) :
      ∃ poly : Polynomial ℝ, poly.natDegree ≤ degree ∧
        ∀ x, |x-t| ≤ 1/width →
          |signedDifference θ (chordLog u δ) x-poly.eval x| ≤ E₀ ∧
          |signedDifference θ (chordCurvature u δ) x-poly.derivative.eval x| ≤ E₁ := by
    obtain ⟨n,poly,hnd,hn,ht⟩ := signed_physical_taylorR h reg j z hz hf hf₁ hsmall
      (show (0:ℝ)<1/2 by norm_num) hδmin ℓ k hl hangle t
    have hn' : (n:ℝ) ≤ 1+(Real.log 8+2*Real.log P)/Real.log 2 := by
      norm_num at hn ⊢
      exact hn
    exact ⟨poly,hnd.trans (Nat.le_floor hn'),ht⟩
  let poly (i : ℤ) := Classical.choose (hpart (l+(i:ℝ)/width))
  have hpdeg (i : ℤ) : (poly i).natDegree ≤ degree := (Classical.choose_spec (hpart _)).1
  have hpap (i : ℤ) (x : ℝ) (hx : x ∈ Icc (l+(i:ℝ)/width) (l+((i:ℝ)+1)/width)) :
      |signedDifference θ (chordLog u δ) x-(poly i).eval x| ≤ E₀ ∧
      |signedDifference θ (chordCurvature u δ) x-(poly i).derivative.eval x| ≤ E₁ := by
    apply (Classical.choose_spec (hpart _)).2
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1),sub_le_iff_le_add]
    exact hx.2.trans_eq (by ring)
  have hZero (k i : ℤ) (hi : i ∈ Finset.Icc i₀ i₁)
      (hx : grid i ∈ Icc (l+(k:ℝ)/width) (l+((k:ℝ)+1)/width))
      (hpop : T ≤ |(poly k).eval (grid i)|) : a i=0 := by
    by_cases hb : A (grid i)=0
    · simp [a,hb]
    have H := hFinePair (grid i) (hgrid i hi) hb
    have H' := (hpap k (grid i) hx).1
    have hp : |(poly k).eval (grid i)| ≤ (M/8)*η+E₀ := by
      have H₀ := abs_sub_le ((poly k).eval (grid i))
        (signedDifference θ (chordLog u δ) (grid i)) 0
      rw [sub_zero,sub_zero,abs_sub_comm ((poly k).eval (grid i))] at H₀
      exact H₀.trans ((add_le_add H' H).trans_eq (add_comm _ _))
    have H₀ : E₀ ≤ (M/8)*η := mul_le_mul_of_nonneg_right hT₀ hη.le
    dsimp [T] at hpop
    have H₁ : 0 < M*η := mul_pos hM' hη
    exfalso
    nlinarith only [H₀,H₁,hp,hpop]
  let S := taylorGridSplit grid a (signedDifference θ (chordLog u δ))
    (signedDifference θ (chordCurvature u δ)) poly degree hlr hwidth hT hDer
    (fun i j hij => add_lt_add_left ((div_lt_div_iff_of_pos_right hU).2 (Int.cast_lt.mpr hij)) _)
    hgrid hpdeg hpap
    (fun i hi => by dsimp only [a]; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,show ‖signedWave (F i)‖=1 from wave_real _ _,mul_one]; exact hA _ (hgrid i hi))
    hZero
  obtain ⟨ζ,hζ₀,hζ,hdEq,hθEq,hDerEq⟩ := ledger_distance_scale (show 1 < P by
    by_contra! H
    have He : P=1 := le_antisymm H hP
    change 128*M^10 ≤ P^(0.0001:ℝ) at hBig
    rw [He,Real.one_rpow] at hBig
    have HH := one_le_pow₀ (show 1 ≤ M by linarith) (n := 10)
    linarith) z hD hD'
  have hθlo : P^(-z.widthExp-ζ)/M ≤ |θ| := by rwa [← hθEq]
  have hθhi : |θ| ≤ M*P^(-z.widthExp-ζ) := by rwa [← hθEq]
  have hθ₀ : θ ≠ 0 := abs_pos.mp ((div_pos (pow_pos_of_large hP _) hM').trans_le hθlo)
  have hS := physical_phase_proxy_speed_budgets hz hζ₀ hζ hP hU hmesh hM he hΛ hΛ'
    hB hB' hθlo hθhi
  obtain ⟨hV,hW,hVS,hWS,hWUS⟩ := hS
  have hE : 0 ≤ E := by unfold E; positivity
  have hGs (q : ℤ×ℕ) (hq : q ∈ S.pieces) :
      let a := grid (S.lo q)
      let b := grid (S.hi q)
      (∀ x ∈ Icc a b, HasDerivAt G (deriv G x) x) ∧
        ((∀ x ∈ Icc a b, V ≤ deriv G x ∧ deriv G x ≤ W) ∨
          (∀ x ∈ Icc a b, -W ≤ deriv G x ∧ deriv G x ≤ -V)) := by
    have hs : Icc (grid (S.lo q)) (grid (S.hi q)) ⊆ Icc l r :=
      Icc_subset_Icc (S.bounds q hq).1 (S.bounds q hq).2
    refine signed_physical_proxyR h reg j z hz hf hf₁
      (a := grid (S.lo q)) (b := grid (S.hi q)) (θ := θ) (B := B) (Λ := Λ)
      hΛ₀ hδ hζ hM he hM₀ hM₁ hBig hδmax hB hB' hθlo
      (fun x hx y hy => hcoarse x (hs hx) y hy) ?_ ?_
    · dsimp only
      intro x hx
      refine (S.value q hq x hx).trans ?_
      dsimp [T,E₀,η]
      nlinarith only [mul_le_mul_of_nonneg_right hT₀ hη.le,show 0 ≤ M*η by positivity]
    · dsimp only
      intro x hx
      have Hlocal := S.derivative q hq x hx
      change |signedDifference θ (chordCurvature u δ) x| ≤ D+E₁ at Hlocal
      refine Hlocal.trans ?_
      have hpow : P^(z.taylorExp-z.betaExp) ≤ P^(z.derivativeExp ζ) := by
        rw [← hDerEq]
        exact le_mul_of_one_le_right (pow_pos_of_large hP _).le hDreal
      have heq : D=(M/2)*P^(z.derivativeExp ζ) := by
        dsimp [D,R,η]
        rw [show M/2*P^(-z.betaExp)*P^z.taylorExp*(d:ℝ) =
          M/2*((P^z.taylorExp*P^(-z.betaExp))*(d:ℝ)) by ring,
          ← Real.rpow_add hp,← sub_eq_add_neg,hDerEq]
      have he₁ : E₁ ≤ (M/2)*P^(z.derivativeExp ζ) :=
        mul_le_mul (hT₁.trans (by linarith : M/8 ≤ M/2)) hpow
          (pow_pos_of_large hP _).le (by positivity)
      rw [heq]
      calc
        (M/2)*P^(z.derivativeExp ζ)+E₁ ≤ (M/2)*P^(z.derivativeExp ζ)+(M/2)*P^(z.derivativeExp ζ) :=
          add_le_add le_rfl he₁
        _ = M*P^(z.derivativeExp ζ) := by ring
  let dF := fun t => G (t/U+X₀)+Λ*signedDifference θ (physicalSlope u) (t/U+X₀)*
    (chordExp δ (chordLog u δ (t/U+X₀))-chordExp δ B)
  have hF (t : ℝ) : HasDerivAt F (dF t) t := physical_phase_deriv hu hρ hU hδ
  have hΦ (t : ℝ) (ht : t/U+X₀ ∈ Icc l r) (hw : w (t/U+X₀) ≠ 0) :
      |dF t-G (t/U+X₀)| ≤ E := by
    dsimp only [dF]
    rw [add_sub_cancel_left]
    exact signed_phase_error_budgetR h reg j hz hf hf₁ hM he hδ hΛ₀ hζ₀ hM₀ hBig hδmax
      hB₀ hB' hθ₀ hθhi hΛ' (hcoarse _ ht) (hFine _ ht hw)
  have hAsm := signed_assemble F dF G (deriv G) A w hlr hU hV hW hP hm hE
    hAv hWv hA hOne hF hVa hVw S hGs hΦ
  have hCLog : 0 ≤ signedDegreeConstant := by
    unfold signedDegreeConstant
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8)
    positivity
  have hCS : 32*M^8 ≤ C := by
    unfold C signedPairBudgetConstant
    have H : 0 ≤ KAM.II.Packet.unitSlope := by unfold KAM.II.Packet.unitSlope; positivity
    nlinarith only [mul_nonneg H (pow_nonneg hM'.le 8),hCLog,hM]
  have hC₁ : 1 ≤ C := (show 1 ≤ 32*M^8 by nlinarith [one_le_pow₀ (by linarith : (1:ℝ)≤M) (n := 8)]).trans hCS
  have hTH := thickness_scale (ell := r-l) hP (Ledger.signed_bounds hz).count_taylor.le
  have hDg : 4*(degree:ℝ)+1 ≤ signedDegreeConstant*P^(0.00001:ℝ) := by
    have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hlog8 := Real.log_nonneg (by norm_num : (1:ℝ)≤8)
    have hlogP := Real.log_nonneg hP
    exact signed_degree_bound hP (Nat.floor_le (by positivity))
  have hCount : ((r-l)*width+2)*(4*(degree:ℝ)+1) ≤ C*H*R*P^(0.00001:ℝ) := by
    have hW' : (r-l)*width+2 ≤ 130*H*R := by
      dsimp [width]
      change 1+(r-l)*R ≤ H*R at hTH
      have H' := mul_nonneg (sub_nonneg.mpr hlr) hR.le
      nlinarith only [hTH,H']
    have hCD : 130*signedDegreeConstant ≤ C := by
      unfold C signedPairBudgetConstant
      have H : 0 ≤ KAM.II.Packet.unitSlope := by unfold KAM.II.Packet.unitSlope; positivity
      nlinarith only [mul_nonneg (pow_nonneg hM'.le 8) (show 0 ≤ 1+2*KAM.II.Packet.unitSlope by linarith),hM]
    calc
      _ ≤ (130*H*R)*(signedDegreeConstant*P^(0.00001:ℝ)) := mul_le_mul hW' hDg (by positivity) (by positivity)
      _ = (130*signedDegreeConstant)*(H*R*P^(0.00001:ℝ)) := by ring
      _ ≤ C*(H*R*P^(0.00001:ℝ)) := mul_le_mul_of_nonneg_right hCD (by positivity)
      _ = _ := by ring
  have hE' : e ≤ C*P^(-z.massExp-0.00025) := by
    have hEC : 4*M^5 ≤ 32*M^8 := by
      nlinarith only [pow_le_pow_right₀ (by linarith : (1:ℝ)≤M) (by norm_num : (5:ℕ)≤8),
        pow_nonneg hM'.le 5]
    have H := ledger_step_budget hP (show 0 ≤ 32*M^8 by positivity) hz hWUS
      (mul_le_mul_of_nonneg_right hEC (pow_pos_of_large hP _).le)
    have hunit : 0 ≤ KAM.II.Packet.unitSlope := by unfold KAM.II.Packet.unitSlope; positivity
    refine (mul_le_mul_of_nonneg_left H hunit).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_pos_of_large hP _).le
    unfold C signedPairBudgetConstant
    nlinarith only [pow_nonneg hM'.le 8,hCLog,hM]
  have hMC : M ≤ C := by
    unfold C signedPairBudgetConstant
    have H : 0 ≤ KAM.II.Packet.unitSlope := by unfold KAM.II.Packet.unitSlope; positivity
    nlinarith only [show 0 ≤ 32*M^8*(1+2*KAM.II.Packet.unitSlope) by positivity,hCLog]
  have hvar : Av+2*Wv ≤ C*H*P^z.chiExp*P^(0.00001:ℝ) :=
    hVar.trans (by gcongr)
  have hTotal := signed_total_budget hP hz hC₁ hU
    ((div_le_div_of_nonneg_left (pow_pos_of_large hP _).le (by positivity) hCS).trans hVS)
    hW (hWS.trans (mul_le_mul_of_nonneg_right hCS hV.le))
    (hWUS.trans (mul_le_mul_of_nonneg_right hCS (pow_pos_of_large hP _).le))
    hmesh (show 0 ≤ e by unfold e KAM.II.Packet.unitSlope; positivity) hE'
    (sub_nonneg.mpr hlr) (le_add_of_nonneg_right (pow_pos_of_large hP _).le)
    (Nat.cast_nonneg (α := ℝ) S.pieces.card) (S.card_bound.trans hCount) hvar
  have hDiscard := signed_discard_budget hP hz hU hmesh hH hDreal hdP hM
    (R := R) (η := η) (T := T) (D := D) rfl hη rfl rfl hCount (by positivity)
  refine hAsm.trans ((add_le_add hTotal hDiscard).trans ?_)
  have heps : P^(-z.massExp) ≤ 1/(d:ℝ) := by
    rw [Real.rpow_neg hp.le,one_div]
    exact inv_anti₀ (by positivity) hdP
  have hLog : 0 ≤ signedLogConstant := by
    unfold signedLogConstant
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    positivity
  refine (add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left heps (show 0 ≤ (35+3*signedLogConstant)*C^3*H by positivity))
    (pow_pos_of_large hP (0.00001:ℝ)).le) _).trans_eq ?_
  unfold signedPairConstant
  dsimp [C]
  ring

end KAM.III

namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Finset Set

theorem physical_signed_fine_pairR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ) (z : Ledger.Point) (hz : Ledger.Domain z)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (ht₀ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32)
    {l r X₀ M δ θ L K ψ₁ ψ₂ : ℝ} {d : ℕ} {i₀ i₁ : ℤ}
    (hlr : l ≤ r) (hD : 1 ≤ d) (hD' : d < ⌊(h.P (j+1):ℝ)^z.massExp⌋₊)
    (hM : 512 ≤ M) (he : Real.exp 1 ≤ M) (hM₀ : curvatureCost₀ ≤ M) (hM₁ : curvatureCost₁ ≤ M)
    (hT₀ : rotatedTaylorCost₀ ≤ M/8) (hT₁ : rotatedTaylorCost₁ ≤ M/8)
    (hBig : 128*M^10 ≤ (h.P (j+1):ℝ)^(0.0001:ℝ))
    (hBig' : 640 ≤ (h.P (j+1):ℝ)^(0.25:ℝ))
    (hδ : (h.U (j+1):ℝ)*δ/(h.P (j+1):ℝ)^(z.mu/100000) ∈ Icc (1/2:ℝ) 2)
    (hleft : ψ₁ ∈ Icc (1/2:ℝ) 2) (hright : ψ₂ ∈ Icc (1/2:ℝ) 2)
    (hB : (h.P (j+1):ℝ)^z.sExp/M ≤ |-(Real.log ψ₂-Real.log ψ₁)/δ|)
    (hB' : |-(Real.log ψ₂-Real.log ψ₁)/δ| ≤ M*(h.P (j+1):ℝ)^z.sExp)
    (hθ : ((d:ℝ)/(h.P (j+1):ℝ)^(z.widthExp+z.massExp))/M ≤ |θ|)
    (hθ' : |θ| ≤ M*((d:ℝ)/(h.P (j+1):ℝ)^(z.widthExp+z.massExp)))
    (hΛ : (h.P (j+1):ℝ)^z.loExp/M ≤ L*δ/(h.U (j+1):ℝ))
    (hΛ' : L*δ/(h.U (j+1):ℝ) ≤ M*(h.P (j+1):ℝ)^z.hiExp)
    (ℓ k : ℤ) (hl : |(ℓ:ℝ)| ≤ 8*(h.P (j+1):ℝ)^z.returnExp)
    (hangle : |θ-((ℓ:ℝ)*ω-k)| ≤ 16*(h.P (j+1):ℝ)^(z.returnExp-1.5))
    (hgrid : ∀ i ∈ Finset.Icc i₀ i₁, (i:ℝ)/(h.U (j+1):ℝ)+X₀ ∈ Icc l r)
    (hcoarse : let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      let B := -(Real.log ψ₂-Real.log ψ₁)/δ
      ∀ x ∈ Icc l r, ∀ y ∈ Icc (min x (x+θ)) (max x (x+θ)), |logCurvature u y-B| ≤ |B|/2)
    (hK : 0 ≤ K) (hK' : 3*fineProductVariationConstant K 0.00001 ≤ M) (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0) (hχ₁ : ∀ v, |v| ≤ 1 → χ v = 1)
    (hχB : ∀ v, |χ v| ≤ 1) (hχLip : ∀ v y, |χ v-χ y| ≤ K*|v-y|) :
    let P := (h.P (j+1):ℝ)
    let U := (h.U (j+1):ℝ)
    let H := r-l+P^(-z.countExp)
    let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
    let A := paperFineProduct χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 1 θ
    let phase := fun n : ℝ => signedDifference θ (signedPhase L δ (Shell.realLift u) (Shell.realLift u))
      (n/U+X₀)
    ‖∑ n ∈ Finset.Icc i₀ i₁, (A ((n:ℝ)/U+X₀):ℂ)*signedWave (phase n)‖/U ≤
      signedPairConstant M*H*P^(0.00001:ℝ)/(d:ℝ) := by
  let P := (h.P (j+1):ℝ)
  let U := (h.U (j+1):ℝ)
  let H := r-l+P^(-z.countExp)
  let B := -(Real.log ψ₂-Real.log ψ₁)/δ
  let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
  let A := paperFineProduct χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 1 θ
  let w := paperFineProduct χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 2 θ
  let V := fineProductVariationConstant K 0.00001 * H*P^z.chiExp*P^(0.00001:ℝ)
  have g := fine_geometry_of_cellR h j hz hδ hleft hright
  have hp := g.p_ge
  have hδmin : 1/2*P^(-(0.5:ℝ)) ≤ δ :=
    (mul_le_mul_of_nonneg_left (pow_order hp (by linarith [g.μ_lo])) (by norm_num)).trans g.shift.1
  have hδmax : δ ≤ M*P^(z.mu/100000-0.5) :=
    g.shift.2.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_pos_of_large hp _).le)
  have hCoef : 0 ≤ fineProductVariationConstant K 0.00001 := by
    unfold fineProductVariationConstant variationBound
    have := Slow.constant_pos 2
    have := Real.log_nonneg (le_max_left (1:ℝ) (256*4*(2/(1/2)+4)))
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    positivity
  have hV : 0 ≤ V := by dsimp [V,H]; positivity
  obtain ⟨hA,hOne,hFine,hFinePair,hVA,hVW⟩ :=
    physicalFine_pair_weightsR h reg j hz (show (0:ℝ)<0.00001 by norm_num)
      hδ hleft hright hBig' hf hf₁ ht₀ hlr hK χ hχ hχ₁ hχB hχLip (θ := θ)
  refine physical_signed_pairR h reg j z hz hf hf₁ hsmall (A := A) (w := w) (B := B)
    hlr hD hD' (by linarith) he hM₀ hM₁ hT₀ hT₁ hBig hδmin hδmax hB hB' hθ hθ' hΛ hΛ' ℓ k hl hangle hgrid
    (fun x _ => hA x) (fun x _ => hOne x) hcoarse
    (fun x _ hx => (hFine x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (pow_pos_of_large hp _).le))
    (fun x _ hx => (hFinePair x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (pow_pos_of_large hp _).le))
    hV hV hVA hVW ?_
  change V+2*V ≤ M*H*P^z.chiExp*P^(0.00001:ℝ)
  calc
    _ = ((3*fineProductVariationConstant K 0.00001)*H)*P^z.chiExp*P^(0.00001:ℝ) := by dsimp [V]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      hK' (by dsimp [H]; positivity)) (pow_pos_of_large hp _).le) (pow_pos_of_large hp _).le

end KAM.III

namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Finset Set

set_option maxHeartbeats 600000 in
theorem signed_fine_oneR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ) (z : Ledger.Point) (hz : Ledger.Domain z)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (ht₀ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32)
    {l r X₀ M δ L K ψ₁ ψ₂ Ce : ℝ} (err : ℤ → ℝ)
    (hlr : l ≤ r) (hCe : 0 ≤ Ce)
    (hM : 512 ≤ M) (he : Real.exp 1 ≤ M) (hM₀ : curvatureCost₀ ≤ M) (hM₁ : curvatureCost₁ ≤ M)
    (hT₀ : rotatedTaylorCost₀ ≤ M/8) (hT₁ : rotatedTaylorCost₁ ≤ M/8)
    (hBig : 128*M^10 ≤ (h.P (j+1):ℝ)^(0.0001:ℝ))
    (hBig' : 640 ≤ (h.P (j+1):ℝ)^(0.25:ℝ))
    (hRet : 64 ≤ (h.P (j+1):ℝ)^(0.12:ℝ))
    (hδ : (h.U (j+1):ℝ)*δ/(h.P (j+1):ℝ)^(z.mu/100000) ∈ Icc (1/2:ℝ) 2)
    (hleft : ψ₁ ∈ Icc (1/2:ℝ) 2) (hright : ψ₂ ∈ Icc (1/2:ℝ) 2)
    (hB : (h.P (j+1):ℝ)^z.sExp/M ≤ |-(Real.log ψ₂-Real.log ψ₁)/δ|)
    (hB' : |-(Real.log ψ₂-Real.log ψ₁)/δ| ≤ M*(h.P (j+1):ℝ)^z.sExp)
    (hΛ : (h.P (j+1):ℝ)^z.loExp/M ≤ L*δ/(h.U (j+1):ℝ))
    (hΛ' : L*δ/(h.U (j+1):ℝ) ≤ M*(h.P (j+1):ℝ)^z.hiExp)
    (hcoarse : let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      let B := -(Real.log ψ₂-Real.log ψ₁)/δ
      ∀ x ∈ Icc l r, |logCurvature u x-B| ≤ |B|/2)
    (hErr :
      let P := (h.P (j+1):ℝ)
      let U := h.U (j+1)
      let ret := h.physical_returns j z hz hRet
      let J := ret.orbit.gridLabel U (CF.num hw (h.index (j+1)))
      let s := physicalGrid (U:ℝ) X₀ l r
      ∀ i < ⌊P^z.massExp⌋₊, ∀ j' < ⌊P^z.massExp⌋₊, i ≠ j' →
        ∀ n ∈ s, n+(J i-J j') ∈ s → |err (n+(J i-J j'))-err n| ≤ Ce*P^(-(0.06:ℝ)))
    (hK : 0 ≤ K) (hK' : 3*fineProductVariationConstant K 0.00001 ≤ M) (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0) (hχ₁ : ∀ v, |v| ≤ 1 → χ v = 1)
    (hχB : ∀ v, |χ v| ≤ 1) (hχLip : ∀ v y, |χ v-χ y| ≤ K*|v-y|) :
    let P := (h.P (j+1):ℝ)
    let U := (h.U (j+1):ℝ)
    let H := r-l+P^(-z.countExp)
    let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
    let s := physicalGrid U X₀ l r
    let A := physicalMask χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 1
    let phase := fun n : ℤ => signedPhase L δ (Shell.realLift u) (Shell.realLift u) ((n:ℝ)/U+X₀)
    ‖∑ n ∈ s, (A ((n:ℝ)/U+X₀):ℂ)*signedWave (phase n+err n)‖/U ≤
      1000*(1+signedPairConstant M+2*KAM.II.Packet.unitSlope*Ce)*H*P^(-z.shiftExp) := by
  classical
  let P := (h.P (j+1):ℝ)
  let U := h.U (j+1)
  let pU := CF.num hw (h.index (j+1))
  let H := r-l+P^(-z.countExp)
  let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
  let ret := h.physical_returns j z hz hRet
  let J := ret.orbit.gridLabel U pU
  let s := physicalGrid (U:ℝ) X₀ l r
  let grid := fun i : ℤ => (i:ℝ)/(U:ℝ)+X₀
  let A := physicalMask χ u P (U:ℝ) (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 1
  let phase := fun n : ℤ => signedPhase L δ (Shell.realLift u) (Shell.realLift u) (grid n)
  let a := weightedCell s (fun i => A (grid i)) (fun i => phase i+err i)
  let C := 1+signedPairConstant M+2*KAM.II.Packet.unitSlope*Ce
  have hp : 1 ≤ P := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hU : 0 < U := ReadyPairs.den_pos hw _
  have hU' : 0 < (U:ℝ) := Nat.cast_pos.mpr hU
  have hmesh := (h.U_square_comparisonR (j+1)).2
  have hb := Ledger.signed_bounds hz
  have hM' : 0 ≤ M := by linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hS : 0 ≤ KAM.II.Packet.unitSlope := by unfold KAM.II.Packet.unitSlope; positivity
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [signedPairConstant_nonneg hM',mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hS) hCe]
  have habs (x : ℝ) : |A x| ≤ 1 := hχB _
  have hcard : (s.card:ℝ)/(U:ℝ) ≤ 2*H := by
    have H' := physicalGrid_card (X₀ := X₀) hU' hlr
    have he : 1/(U:ℝ) ≤ 2*P^(-z.countExp) := by
      have Hb : P^z.countExp ≤ 2*(U:ℝ) :=
        (pow_order hp (by linarith [hb.count_taylor,hb.taylor_hi])).trans hmesh
      rw [Real.rpow_neg (zero_lt_one.trans_le hp).le,← div_eq_mul_inv]
      exact (div_le_div_iff₀ hU' (pow_pos_of_large hp _)).2 (by linarith)
    change _ ≤ 2*(r-l+P^(-z.countExp))
    linarith only [H',he,sub_nonneg.mpr hlr]
  have hCorr (i : ℕ) (hi : i < ⌊P^z.massExp⌋₊) (j' : ℕ) (hj : j' < ⌊P^z.massExp⌋₊) (hij : i ≠ j') :
      ‖cellCorrelation a s (J i-J j')‖/(U:ℝ) ≤ C*H*P^(0.00002:ℝ)*(cellDistance i j':ℝ)⁻¹ := by
    let d := J i-J j'
    let θ := (d:ℝ)/(U:ℝ)
    let ℓ := ret.orbit.lag i-ret.orbit.lag j'
    let k := ret.orbit.winding i-ret.orbit.winding j'
    let l' := max l (l-θ)
    let r' := min r (r-θ)
    let s' := physicalGrid (U:ℝ) X₀ l' r'
    have hs' : s.filter (fun n => n+d ∈ s)=s' := physicalGrid_overlap hU' d
    have hθE : θ=(J i:ℝ)/(U:ℝ)-(J j':ℝ)/(U:ℝ) := by dsimp [θ,d]; rw [Int.cast_sub,sub_div]
    have hPairθ := ret.separated i hi j' hj hij
    change (cellDistance i j':ℝ)/(4*P^(z.widthExp+z.massExp)) ≤
      |(J i:ℝ)/(U:ℝ)-(J j':ℝ)/(U:ℝ)| ∧
      |(J i:ℝ)/(U:ℝ)-(J j':ℝ)/(U:ℝ)| ≤
        7*(cellDistance i j':ℝ)/P^(z.widthExp+z.massExp) at hPairθ
    rw [← hθE] at hPairθ
    have hΘlo :
        ((cellDistance i j':ℝ)/P^(z.widthExp+z.massExp))/M ≤ |θ| := by
      refine le_trans ?_ hPairθ.1
      rw [div_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by norm_num) (pow_pos_of_large hp _))
        (by nlinarith [mul_le_mul_of_nonneg_right (show (4:ℝ)≤M by linarith) (pow_pos_of_large hp (z.widthExp+z.massExp)).le])
    have hΘhi : |θ| ≤ M*((cellDistance i j':ℝ)/P^(z.widthExp+z.massExp)) := by
      have hn : 0 ≤ (cellDistance i j':ℝ)/P^(z.widthExp+z.massExp) := by positivity
      rw [mul_div_assoc] at hPairθ
      exact hPairθ.2.trans (mul_le_mul_of_nonneg_right (show (7:ℝ)≤M by linarith) hn)
    have hangle : |θ-((ℓ:ℝ)*ω-k)| ≤ 16*P^(z.returnExp-1.5) := by
      simpa only [hθE,ℓ,k,J] using ret.angle i hi j' hj
    have hd₁ := cellDistance_ge_one hij
    have hd₂ : cellDistance i j' < ⌊P^z.massExp⌋₊ := by unfold cellDistance; omega
    have hι : P^(-(0.06:ℝ)) ≤ (cellDistance i j':ℝ)⁻¹ := by
      rw [Real.rpow_neg (zero_lt_one.trans_le hp).le]
      have hd' : (cellDistance i j':ℝ) ≤ P^(0.06:ℝ) :=
        ((Nat.cast_le.mpr hd₂.le).trans (Nat.floor_le (pow_pos_of_large hp _).le)).trans
          (pow_order hp (by linarith [hb.mass_hi]))
      exact inv_anti₀ (Nat.cast_pos.mpr hd₁) hd'
    have hPerm : ∀ n ∈ s, n+d ∈ s → |err (n+d)-err n| ≤ Ce*P^(-(0.06:ℝ)) :=
      hErr i hi j' hj hij
    let a₀ := weightedCell s (fun n => A (grid n)) phase
    have hDiff := weightedCell_remove_increment s (fun n => A (grid n)) phase err d
      (fun n _ => habs _) hPerm
    have hDnorm : ‖cellCorrelation a s d-cellCorrelation a₀ s d‖/(U:ℝ) ≤
        2*KAM.II.Packet.unitSlope*Ce*H*(cellDistance i j':ℝ)⁻¹ := by
      refine (div_le_div_of_nonneg_right hDiff hU'.le).trans ?_
      have hcard' := (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (filter_subset (fun n => n+d ∈ s) s))) hU'.le).trans hcard
      rw [mul_div_right_comm,mul_div_right_comm]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right hcard' hS)
        (mul_le_mul_of_nonneg_left hι hCe) (by positivity) (by positivity)).trans_eq ?_
      ring
    have hPure : ‖cellCorrelation a₀ s d‖/(U:ℝ) ≤
        signedPairConstant M*H*P^(0.00001:ℝ)/(cellDistance i j':ℝ) := by
      by_cases hEmpty : s'.Nonempty
      · obtain ⟨n,hn⟩ := hEmpty
        have Hn := (mem_physicalGrid hU' n).1 hn
        have hℓr : l' ≤ r' := Hn.1.trans Hn.2
        have hH' : r'-l'+P^(-z.countExp) ≤ H := by
          have H₁ : l ≤ l' := le_max_left _ _
          have H₂ : r' ≤ r := min_le_left _ _
          dsimp [H]
          linarith only [H₁,H₂]
        have hCoarse (x : ℝ) (hx : x ∈ Icc l' r') (y : ℝ)
            (hy : y ∈ Icc (min x (x+θ)) (max x (x+θ))) :
            |logCurvature u y-(-(Real.log ψ₂-Real.log ψ₁)/δ)| ≤ |-(Real.log ψ₂-Real.log ψ₁)/δ|/2 := by
          have hx' : x ∈ Icc l r := ⟨(le_max_left _ _).trans hx.1,hx.2.trans (min_le_left _ _)⟩
          have hθ' : x+θ ∈ Icc l r := ⟨by linarith only [(le_max_right l (l-θ)).trans hx.1],
            by linarith only [hx.2.trans (min_le_right r (r-θ))]⟩
          exact hcoarse y ⟨(le_min hx'.1 hθ'.1).trans hy.1,hy.2.trans (max_le hx'.2 hθ'.2)⟩
        have hpair := physical_signed_fine_pairR h reg j z hz hf hf₁ hsmall ht₀ (l := l') (r := r')
          (X₀ := X₀) (i₀ := ⌈(U:ℝ)*(l'-X₀)⌉) (i₁ := ⌊(U:ℝ)*(r'-X₀)⌋)
          hℓr hd₁ hd₂ hM he hM₀ hM₁ hT₀ hT₁ hBig hBig' hδ hleft hright hB hB'
          hΘlo hΘhi hΛ hΛ' ℓ k (ret.lag_pair i hi j' hj) hangle
          (fun i hi => (mem_physicalGrid hU' i).1 hi) hCoarse hK hK' χ hχ hχ₁ hχB hχLip
        have hId := correlation_grid_shift (X₀ := X₀) (l := l) (r := r) hU' u χ P
          (z.mu/100000) z.betaExp δ ψ₁ ψ₂ L d
        change cellCorrelation a₀ s d = _ at hId
        rw [hId]
        exact hpair.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hH' (signedPairConstant_nonneg hM'))
          (pow_pos_of_large hp _).le) (Nat.cast_nonneg _))
      · have H := Finset.not_nonempty_iff_eq_empty.mp hEmpty
        have hId := correlation_grid_shift (X₀ := X₀) (l := l) (r := r) hU' u χ P
          (z.mu/100000) z.betaExp δ ψ₁ ψ₂ L d
        change cellCorrelation a₀ s d =
          ∑ n ∈ s', (paperFineProduct χ u P (U:ℝ) (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 1 θ (grid n):ℂ)*
            signedWave (signedDifference θ (signedPhase L δ (Shell.realLift u) (Shell.realLift u)) (grid n)) at hId
        rw [hId,H,sum_empty,norm_zero,zero_div]
        exact div_nonneg (mul_nonneg (mul_nonneg (signedPairConstant_nonneg hM') hH)
          (pow_pos_of_large hp _).le) (Nat.cast_nonneg _)
    have hnorm := norm_add_le (cellCorrelation a s d-cellCorrelation a₀ s d) (cellCorrelation a₀ s d)
    rw [sub_add_cancel] at hnorm
    refine (div_le_div_of_nonneg_right hnorm hU'.le).trans ?_
    rw [add_div]
    have hpow : 1 ≤ P^(0.00001:ℝ) := Real.one_le_rpow hp (by norm_num)
    have hpp : P^(0.00001:ℝ) ≤ P^(0.00002:ℝ) := pow_order hp (by norm_num)
    have hFactor : 0 ≤ (cellDistance i j':ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hsum : (2*KAM.II.Packet.unitSlope*Ce*H+signedPairConstant M*H*P^(0.00001:ℝ)) ≤
        C*H*P^(0.00002:ℝ) := by
      have h₁ := mul_le_mul_of_nonneg_left (hpow.trans hpp)
        (show 0 ≤ 2*KAM.II.Packet.unitSlope*Ce*H by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hpp
        (mul_nonneg (signedPairConstant_nonneg hM') hH)
      dsimp [C]
      nlinarith only [h₁,h₂,mul_nonneg hH (pow_pos_of_large hp (0.00002:ℝ)).le]
    refine (add_le_add hDnorm hPure).trans ?_
    rw [div_eq_mul_inv,← add_mul]
    exact mul_le_mul_of_nonneg_right hsum hFactor
  have H := signed_one_from_pair_bounds ret hz hp hU hmesh hlr hC
    (a := a) (s := s) (X₀ := X₀) (fun i hi => if_neg hi) (fun i hi => by
      simp only [a,weightedCell,if_pos hi,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      rw [show ‖signedWave (phase i+err i)‖=1 from wave_real _ _,mul_one]
      exact habs _)
    (fun i hi => (mem_physicalGrid hU' i).1 hi) hCorr
  change ‖∑ n ∈ s, (A (grid n):ℂ)*signedWave (phase n+err n)‖/(U:ℝ) ≤ _
  have heq : ∑ i ∈ s, a i=∑ i ∈ s, (A (grid i):ℂ)*signedWave (phase i+err i) := by
    exact sum_congr rfl (fun i hi => if_pos hi)
  rw [← heq]
  exact H

end KAM.III

namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Finset Set

set_option maxHeartbeats 600000 in
theorem signed_fine_physicalR {ω C t : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ) (z : Ledger.Point) (hz : Ledger.Domain z)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (ht₀ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32)
    {l r X₀ Xd M δ L K ψ₁ ψ₂ τ s₀ : ℝ} {B : Strip.Seq}
    (phys : Flow.Physical (h.U (j+1)) ω (h.P (j+1)) t B)
    (hL : 0 ≤ L) (hL' : L ≤ lStar (h.P (j+1)))
    (hlr : l ≤ r)
    (hM : 512 ≤ M) (he : Real.exp 1 ≤ M) (hM₀ : curvatureCost₀ ≤ M) (hM₁ : curvatureCost₁ ≤ M)
    (hT₀ : rotatedTaylorCost₀ ≤ M/8) (hT₁ : rotatedTaylorCost₁ ≤ M/8)
    (hBig : 128*M^10 ≤ (h.P (j+1):ℝ)^(0.0001:ℝ))
    (hBig' : 640 ≤ (h.P (j+1):ℝ)^(0.25:ℝ))
    (hRet : 64 ≤ (h.P (j+1):ℝ)^(0.12:ℝ))
    (hδ : (h.U (j+1):ℝ)*δ/(h.P (j+1):ℝ)^(z.mu/100000) ∈ Icc (1/2:ℝ) 2)
    (hleft : ψ₁ ∈ Icc (1/2:ℝ) 2) (hright : ψ₂ ∈ Icc (1/2:ℝ) 2)
    (hB : (h.P (j+1):ℝ)^z.sExp/M ≤ |-(Real.log ψ₂-Real.log ψ₁)/δ|)
    (hB' : |-(Real.log ψ₂-Real.log ψ₁)/δ| ≤ M*(h.P (j+1):ℝ)^z.sExp)
    (hΛ : (h.P (j+1):ℝ)^z.loExp/M ≤ L*δ/(h.U (j+1):ℝ))
    (hΛ' : L*δ/(h.U (j+1):ℝ) ≤ M*(h.P (j+1):ℝ)^z.hiExp)
    (hcoarse : let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      let B := -(Real.log ψ₂-Real.log ψ₁)/δ
      ∀ x ∈ Icc l r, |logCurvature u x-B| ≤ |B|/2)
    (hK : 0 ≤ K) (hK' : 3*fineProductVariationConstant K 0.00001 ≤ M) (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0) (hχ₁ : ∀ v, |v| ≤ 1 → χ v = 1)
    (hχB : ∀ v, |χ v| ≤ 1) (hχLip : ∀ v y, |χ v-χ y| ≤ K*|v-y|) :
    let P := (h.P (j+1):ℝ)
    let U := (h.U (j+1):ℝ)
    let H := r-l+P^(-z.countExp)
    let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
    let s := physicalGrid U X₀ l r
    let err := physicalCorrection B L U Xd τ s₀
    let A := physicalMask χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 1
    let phase := fun n : ℤ => signedPhase L δ (Shell.realLift u) (Shell.realLift u) ((n:ℝ)/U+X₀)
    ‖∑ n ∈ s, (A ((n:ℝ)/U+X₀):ℂ)*signedWave (phase n+err n)‖/U ≤
      1000*(1+signedPairConstant M+2*KAM.II.Packet.unitSlope*2)*H*P^(-z.shiftExp) := by
  let P := (h.P (j+1):ℝ)
  let U := h.U (j+1)
  let ret := h.physical_returns j z hz hRet
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hLarge : 16 ≤ P^(0.0001:ℝ) := by
    refine le_trans ?_ hBig
    have H : 1 ≤ M := by linarith
    nlinarith only [one_le_pow₀ H (n := 10)]
  refine signed_fine_oneR h reg j z hz hf hf₁ hsmall ht₀
    (physicalCorrection B L U Xd τ s₀) hlr (by norm_num) hM he hM₀ hM₁ hT₀ hT₁ hBig hBig' hRet
    hδ hleft hright hB hB' hΛ hΛ' hcoarse ?_ hK hK' χ hχ hχ₁ hχB hχLip
  dsimp only
  intro i hi k hk _ n _ _
  exact ret.physical_grid_error phys hz hP hLarge hL hL' hi hk n

end KAM.III
