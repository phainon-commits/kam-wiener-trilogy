import KAM.III.SignedFineOne
import KAM.III.SignedPhysicalError

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Finset Set

set_option maxHeartbeats 600000 in
theorem signed_fine_physical {ω C t : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (z : Ledger.Point) (hz : Ledger.Domain z)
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
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hLarge : 16 ≤ P^(0.0001:ℝ) := by
    refine le_trans ?_ hBig
    have H : 1 ≤ M := by linarith
    nlinarith only [one_le_pow₀ H (n := 10)]
  refine signed_fine_one h reg j z hz hf hf₁ hsmall ht₀
    (physicalCorrection B L U Xd τ s₀) hlr (by norm_num) hM he hM₀ hM₁ hT₀ hT₁ hBig hBig' hRet
    hδ hleft hright hB hB' hΛ hΛ' hcoarse ?_ hK hK' χ hχ hχ₁ hχB hχLip
  dsimp only
  intro i hi k hk _ n _ _
  exact ret.physical_grid_error phys hz hP hLarge hL hL' hi hk n

end KAM.III