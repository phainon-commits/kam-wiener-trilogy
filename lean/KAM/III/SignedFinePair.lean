import KAM.III.SignedPair
import KAM.III.SignedFineSupport

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Finset Set

theorem physical_signed_fine_pair {ω C : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (z : Ledger.Point) (hz : Ledger.Domain z)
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
  have g := fine_geometry_of_cell h j hz hδ hleft hright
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
    physicalFine_pair_weights h reg j hz (show (0:ℝ)<0.00001 by norm_num)
      hδ hleft hright hBig' hf hf₁ ht₀ hlr hK χ hχ hχ₁ hχB hχLip (θ := θ)
  refine physical_signed_pair h reg j z hz hf hf₁ hsmall (A := A) (w := w) (B := B)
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
