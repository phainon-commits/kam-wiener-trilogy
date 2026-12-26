import KAM.III.SignedProxyScale

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Set

theorem signed_phase_error_budget {ω C : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) {z : Ledger.Point} (hz : Ledger.Domain z)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    {M δ θ B Λ x ζ : ℝ} (hM : 2 ≤ M) (he : Real.exp 1 ≤ M) (hδ : 0 < δ) (hΛ : 0 < Λ)
    (hζ₀ : 0 ≤ ζ) (hM₀ : curvatureCost₀ ≤ M)
    (hBig : 128*M^10 ≤ (h.P (j+1):ℝ)^(0.0001:ℝ))
    (hδmax : δ ≤ M*(h.P (j+1):ℝ)^(z.mu/100000-0.5))
    (hB₀ : B ≠ 0) (hB : |B| ≤ M*(h.P (j+1):ℝ)^z.sExp)
    (hθ₀ : θ ≠ 0) (hθ : |θ| ≤ M*(h.P (j+1):ℝ)^(-z.widthExp-ζ))
    (hΛ' : Λ ≤ M*(h.P (j+1):ℝ)^z.hiExp)
    (hcoarse :
      let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      ∀ t ∈ Icc (min x (x+θ)) (max x (x+θ)), |logCurvature u t-B| ≤ |B|/2)
    (hFine :
      let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      |chordLog u δ x-B| ≤ M*(h.P (j+1):ℝ)^(-z.betaExp)) :
    let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
    |Λ*signedDifference θ (physicalSlope u) x*(chordExp δ (chordLog u δ x)-chordExp δ B)| ≤
      (4*M^5)*(h.P (j+1):ℝ)^(-2*z.shiftExp-0.00035) := by
  let P := (h.P (j+1):ℝ)
  let N := ⌊P^(0.49999:ℝ)⌋₊
  let u := axisPrefix ω f N
  let c := logCurvature u
  let A := physicalSlope u
  let b := chordLog u δ
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hp := zero_lt_one.trans_le hP
  have hMp : 0 < M := by linarith
  have hN : 0 < N := Nat.floor_pos.mpr (Real.one_le_rpow hP (by norm_num))
  have hN' : (N:ℝ) ≤ P^(0.49999:ℝ) := Nat.floor_le (pow_pos_of_large hP _).le
  have hU := Relative.prefix_solution reg hw hf hN
  change Solution ω ((1/32:ℝ)/N) _ u at hU
  have hρ : 0 < (1/32:ℝ)/N := by positivity
  have hδSmall {s v : ℝ} (hs : z.mu/100000-0.5+s ≤ -(0.0001:ℝ)) (h : |v| ≤ M*P^s) : |δ*v| ≤ 1 := by
    have hMpow : M^2 ≤ P^(0.0001:ℝ) :=
      (pow_le_pow_right₀ (by linarith : 1 ≤ M) (by norm_num : (2:ℕ) ≤ 10)).trans
        ((le_mul_of_one_le_left (pow_nonneg hMp.le 10) (by norm_num : (1:ℝ) ≤ 128)).trans hBig)
    rw [abs_mul,abs_of_pos hδ]
    refine (mul_le_mul hδmax h (abs_nonneg _) (by positivity)).trans ?_
    rw [show (M*P^(z.mu/100000-0.5))*(M*P^s) =
      M^2*(P^(z.mu/100000-0.5)*P^s) by ring,← Real.rpow_add hp]
    refine (mul_le_mul hMpow (pow_order hP hs) (by positivity) (pow_pos_of_large hP _).le).trans_eq ?_
    rw [← Real.rpow_add hp,show (0.0001:ℝ)+(-0.0001)=0 by norm_num,Real.rpow_zero]
  have hμ := (Ledger.all_bounds hz).mu.2
  have hδB := hδSmall (by linarith [(ledger_s_bounds hz).2]) hB
  have hbN : |b x| ≤ M*P^(0.0484:ℝ) := by
    refine signed_chord_mv hδ (fun y _ => logSlope_hasDeriv hU hρ y) (fun y _ => ?_)
    have H := (signed_curvature_bounds h reg j hf hf₁ hN hN' y).1
    rw [physicalCurvatureJet_zero hU.deriv hρ.le] at H
    exact H.trans (mul_le_mul_of_nonneg_right hM₀ (pow_pos_of_large hP _).le)
  have hδb := hδSmall (by linarith) hbN
  obtain ⟨v,hv,hve⟩ := signed_slope_factor (a := 1/2) (M := 2) hθ₀ hB₀ (by norm_num)
    (fun y _ => physicalSlope_hasDeriv hU hρ y)
    (fun y hy => ⟨⟨physicalSlope_ge hU hρ.le y,physicalSlope_le_two hU hρ.le y⟩,hcoarse y hy⟩)
  have hΔA : |signedDifference θ A x| ≤ 4*|B| *|θ| := by
    rw [hve,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ v by linarith [hv.1])]
    calc
      _ ≤ (|B| *|θ|)*4 := mul_le_mul_of_nonneg_left (by linarith [hv.2]) (by positivity)
      _ = _ := by ring
  have H := signed_phase_accuracy hδ hδB hδb hΛ.le hΔA hFine
  refine H.trans ?_
  let p := z.hiExp+z.sExp+(-z.widthExp-ζ)+(-z.betaExp)
  calc
    _ ≤ (M*P^z.hiExp)*(4*(M*P^z.sExp)*(M*P^(-z.widthExp-ζ)))*
        (M*(M*P^(-z.betaExp))) := by gcongr
    _ = (4*M^5)*P^p := by
      rw [show (M*P^z.hiExp)*(4*(M*P^z.sExp)*(M*P^(-z.widthExp-ζ)))*
        (M*(M*P^(-z.betaExp))) = (4*M^5)*(P^z.hiExp*P^z.sExp*P^(-z.widthExp-ζ)*P^(-z.betaExp)) by ring,
        ← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_order hP (by dsimp [p]; linarith [z.proxy_error_upper hζ₀]))
      (by positivity)

end KAM.III
