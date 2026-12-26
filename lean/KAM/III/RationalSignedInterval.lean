import KAM.III.RationalPhysicalFine
import KAM.III.RationalSignedBridge

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Finset Set

structure SignedNearCoordinates (v : Strip.Seq) (U ν z s : ℝ) where
  τ : ℝ
  τ_eq : τ=ν/U

namespace SignedNearCoordinates
variable {v : Strip.Seq} {U ν z s : ℝ}

def t (_ : SignedNearCoordinates v U ν z s) : ℝ := z/U

def origin (g : SignedNearCoordinates v U ν z s) : ℝ := Flow.liftJet v 0 g.t

def delta (g : SignedNearCoordinates v U ν z s) : ℝ := g.τ+Flow.liftJet v 0 (g.t+s)-g.origin

def left (g : SignedNearCoordinates v U ν z s) : ℝ := Flow.liftJet v 1 g.t

def right (g : SignedNearCoordinates v U ν z s) : ℝ := Flow.liftJet v 1 (g.t+s)

def target (g : SignedNearCoordinates v U ν z s) : ℝ := -(Real.log g.right-Real.log g.left)/g.delta

end SignedNearCoordinates

set_option maxHeartbeats 600000 in
theorem rational_signed_interval {ω C t : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (q : Ledger.Point) (hq : Ledger.Domain q)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (ht₀ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32)
    {v B : Strip.Seq} {ζ s ν l r M L K : ℝ}
    (g : SignedNearCoordinates v (h.U (j+1):ℝ) ν ζ s)
    (hν : ν=(h.P (j+1):ℝ)^(q.mu/100000))
    (phys : Flow.Physical (h.U (j+1)) ω (h.P (j+1)) t B)
    (hL : 0 ≤ L) (hL' : L ≤ lStar (h.P (j+1)))
    (hlr : l ≤ r)
    (hM : 512 ≤ M) (he : Real.exp 1 ≤ M) (hM₀ : curvatureCost₀ ≤ M) (hM₁ : curvatureCost₁ ≤ M)
    (hT₀ : rotatedTaylorCost₀ ≤ M/8) (hT₁ : rotatedTaylorCost₁ ≤ M/8)
    (hBig : 128*M^10 ≤ (h.P (j+1):ℝ)^(0.0001:ℝ))
    (hBig' : 640 ≤ (h.P (j+1):ℝ)^(0.25:ℝ))
    (hRet : 64 ≤ (h.P (j+1):ℝ)^(0.12:ℝ))
    (hGeom : FineGeometry (h.P (j+1):ℝ) (h.U (j+1):ℝ) (q.mu/100000) g.delta g.left g.right)
    (hB : (h.P (j+1):ℝ)^q.sExp/M ≤ |g.target|)
    (hB' : |g.target| ≤ M*(h.P (j+1):ℝ)^q.sExp)
    (hΛ : (h.P (j+1):ℝ)^q.loExp/M ≤ L*g.delta/(h.U (j+1):ℝ))
    (hΛ' : L*g.delta/(h.U (j+1):ℝ) ≤ M*(h.P (j+1):ℝ)^q.hiExp)
    (hcoarse : let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      ∀ x ∈ Icc (l+g.origin) (r+g.origin), |logCurvature u x-g.target| ≤ |g.target|/2)
    (hK : 0 ≤ K) (hK' : 3*fineProductVariationConstant K 0.00001 ≤ M) (χ : ℝ → ℝ)
    (hχ : ∀ x, 2 ≤ |x| → χ x=0) (hχ₁ : ∀ x, |x| ≤ 1 → χ x=1)
    (hχB : ∀ x, |χ x| ≤ 1) (hχLip : ∀ x y, |χ x-χ y| ≤ K*|x-y|) :
    let P := (h.P (j+1):ℝ)
    let U := (h.U (j+1):ℝ)
    let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
    let a (n : ℤ) := χ (fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν g.τ ((n:ℝ)/U) s 0 ζ/P^(-q.betaExp))
    let phase (n : ℤ) := fastPurePhase (Flow.liftJet u 0) (Flow.liftJet v 0) L U g.τ ((n:ℝ)/U) s ζ
    let err := physicalCorrection B L U g.t g.τ s
    ‖∑ n ∈ physicalGrid U 0 l r, (a n:ℂ)*signedWave (phase n+err n)‖/U ≤
      1000*(1+signedPairConstant M+2*KAM.II.Packet.unitSlope*2)*(r-l+P^(-q.countExp))*P^(-q.shiftExp) := by
  let P := (h.P (j+1):ℝ)
  let U := (h.U (j+1):ℝ)
  let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
  have H := signed_fine_physical h reg j q hq hf hf₁ hsmall ht₀
    (l := l+g.origin) (r := r+g.origin) (X₀ := g.origin) (Xd := g.t) (s₀ := s) (τ := g.τ)
    phys hL hL' (add_le_add hlr le_rfl) hM he hM₀ hM₁ hT₀ hT₁ hBig hBig' hRet
    ⟨hGeom.dl,hGeom.du⟩ hGeom.left hGeom.right hB hB' hΛ hΛ' hcoarse hK hK' χ hχ hχ₁ hχB hχLip
  dsimp only at H
  rw [physicalGrid_translate_interval,add_sub_add_right_eq_sub] at H
  refine le_of_eq_of_le ?_ H
  congr 2
  apply sum_congr rfl
  intro n _
  exact (physicalFine_phase_exact u v B χ hν n).symm

end KAM.III
