import KAM.III.PairQuietSignedMass
import KAM.III.RationalActualGroup

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Finset Set Polynomial

set_option maxHeartbeats 600000 in
theorem quiet_rational_signed_interval {ω C t : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hquiet : (blocks j).loud=false) (q : Ledger.Point) (hq : Ledger.Domain q)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (ht₀ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32)
    {v B : Strip.Seq} {ζ s ν l r M L K : ℝ}
    (g : SignedNearCoordinates v ((blocks j).U.curr:ℝ) ν ζ s)
    (hν : ν=((blocks j).P.curr:ℝ)^(q.mu/100000))
    (phys : Flow.Physical ((blocks j).U.curr) ω ((blocks j).P.curr) t B)
    (hL : 0 ≤ L) (hL' : L ≤ lStar ((blocks j).P.curr))
    (hlr : l ≤ r)
    (hM : 512 ≤ M) (he : Real.exp 1 ≤ M) (hM₀ : curvatureCost₀ ≤ M) (hM₁ : curvatureCost₁ ≤ M)
    (hT₀ : rotatedTaylorCost₀ ≤ M/8) (hT₁ : rotatedTaylorCost₁ ≤ M/8)
    (hBig : 128*M^10 ≤ ((blocks j).P.curr:ℝ)^(0.0001:ℝ))
    (hBig' : 640 ≤ ((blocks j).P.curr:ℝ)^(0.25:ℝ))
    (hRet : 64 ≤ ((blocks j).P.curr:ℝ)^(0.12:ℝ))
    (hGeom : FineGeometry ((blocks j).P.curr:ℝ) ((blocks j).U.curr:ℝ) (q.mu/100000) g.delta g.left g.right)
    (hB : ((blocks j).P.curr:ℝ)^q.sExp/M ≤ |g.target|)
    (hB' : |g.target| ≤ M*((blocks j).P.curr:ℝ)^q.sExp)
    (hΛ : ((blocks j).P.curr:ℝ)^q.loExp/M ≤ L*g.delta/((blocks j).U.curr:ℝ))
    (hΛ' : L*g.delta/((blocks j).U.curr:ℝ) ≤ M*((blocks j).P.curr:ℝ)^q.hiExp)
    (hcoarse : let u := axisPrefix ω f ⌊((blocks j).P.curr:ℝ)^(0.49999:ℝ)⌋₊
      ∀ x ∈ Icc (l+g.origin) (r+g.origin), |logCurvature u x-g.target| ≤ |g.target|/2)
    (hK : 0 ≤ K) (hK' : 3*fineProductVariationConstant K 0.00001 ≤ M) (χ : ℝ → ℝ)
    (hχ : ∀ x, 2 ≤ |x| → χ x=0) (hχ₁ : ∀ x, |x| ≤ 1 → χ x=1)
    (hχB : ∀ x, |χ x| ≤ 1) (hχLip : ∀ x y, |χ x-χ y| ≤ K*|x-y|) :
    let P := ((blocks j).P.curr:ℝ)
    let U := ((blocks j).U.curr:ℝ)
    let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
    let a (n : ℤ) := χ (fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν g.τ ((n:ℝ)/U) s 0 ζ/P^(-q.betaExp))
    let phase (n : ℤ) := fastPurePhase (Flow.liftJet u 0) (Flow.liftJet v 0) L U g.τ ((n:ℝ)/U) s ζ
    let err := physicalCorrection B L U g.t g.τ s
    ‖∑ n ∈ physicalGrid U 0 l r, (a n:ℂ)*signedWave (phase n+err n)‖/U ≤
      1000*(1+signedPairConstant M+2*KAM.II.Packet.unitSlope*2)*(r-l+P^(-q.countExp))*P^(-q.shiftExp) := by
  let P := ((blocks j).P.curr:ℝ)
  let U := ((blocks j).U.curr:ℝ)
  let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
  have H := quiet_fine_physical h reg j hquiet q hq hf hf₁ hsmall ht₀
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

set_option maxHeartbeats 600000 in
theorem quiet_rationalIntervalValue_bound {ω C t : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hquiet : (blocks j).loud=false)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (ht₀ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32)
    {v B : Strip.Seq} {ν z s L M w γ n₀ a b K : ℝ}
    (phys : Flow.Physical ((blocks j).U.curr) ω ((blocks j).P.curr) t B)
    (hL : 0 ≤ L) (hL' : L ≤ lStar ((blocks j).P.curr))
    (hM : 512 ≤ M) (he : Real.exp 1 ≤ M) (hM₀ : curvatureCost₀ ≤ M) (hM₁ : curvatureCost₁ ≤ M)
    (hT₀ : rotatedTaylorCost₀ ≤ M/8) (hT₁ : rotatedTaylorCost₁ ≤ M/8)
    (hBig : 128*M^10 ≤ ((blocks j).P.curr:ℝ)^(0.0001:ℝ))
    (hBig' : 640 ≤ ((blocks j).P.curr:ℝ)^(0.25:ℝ))
    (hRet : 64 ≤ ((blocks j).P.curr:ℝ)^(0.12:ℝ))
    (hK : 0 ≤ K) (hK' : 3*fineProductVariationConstant K 0.00001 ≤ M) (χ : ℝ → ℝ)
    (hχ : ∀ x, 2 ≤ |x| → χ x=0) (hχ₁ : ∀ x, |x| ≤ 1 → χ x=1)
    (hχB : ∀ x, |χ x| ≤ 1) (hχLip : ∀ x y, |χ x-χ y| ≤ K*|x-y|) :
    let P := ((blocks j).P.curr:ℝ)
    let U := ((blocks j).U.curr:ℝ)
    let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
    ∀ d : RationalSignedIntervalData u v P U ν z s L M w γ n₀ a b,
      ‖rationalIntervalValue u v B χ P U ν z s L a b d.ledger.betaExp‖ ≤
        rationalIntervalConstant M*P^(-(w-γ+0.0002))*(b-a+P^(-(0.1205+n₀))) := by
  let P := ((blocks j).P.curr:ℝ)
  let U := ((blocks j).U.curr:ℝ)
  let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
  dsimp only
  intro d
  let g : SignedNearCoordinates v U ν z s := ⟨ν/U,rfl⟩
  have hU : 0 < U := Nat.cast_pos.mpr ((blocks j).U_valid.1.trans_le (blocks j).U_valid.2)
  have H := quiet_rational_signed_interval h reg j hquiet d.ledger d.domain hf hf₁ hsmall ht₀ g d.lag phys
    hL hL' d.ordered hM he hM₀ hM₁ hT₀ hT₁ hBig hBig' hRet d.geometry
    d.target.1 d.target.2 d.scale.1 d.scale.2 d.coarse hK hK' χ hχ hχ₁ hχB hχLip
  dsimp only at H
  have hShift : d.ledger.shiftExp=w-γ+0.0002 := by
    linarith only [d.ledger.lag_balance,d.width_layer,d.denominator_layer]
  rw [hShift,d.count_exp] at H
  unfold rationalIntervalValue
  dsimp only
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hU]
  refine H.trans_eq ?_
  unfold rationalIntervalConstant
  ring

set_option maxHeartbeats 900000 in
theorem quiet_rational_actual_group {ω C t : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hquiet : (blocks j).loud=false)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (ht₀ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32)
    {v B : Strip.Seq} {p : ℝ[X]} {target : ℚ → ℝ} {width : ℝ} {Q : Finset ℚ}
    {boundary : Finset ℝ} {grid : ℤ → ℝ} {l r : ℤ}
    (part : RationalBandPartition p target width Q boundary grid l r)
    (hg : StrictMono grid) (hgo : 0 ≤ grid l) (hg₁ : grid r ≤ 1)
    {D : ℕ} (hD : 0 < D) {S : Finset (ℕ×ℚ)}
    {z L M K n₀ w γ C₀ C₁ : ℝ} (shift : ℕ×ℚ → ℝ)
    (left right : (ℕ×ℚ) → (ℚ×ℕ) → ℝ)
    (phys : Flow.Physical ((blocks j).U.curr) ω ((blocks j).P.curr) t B)
    (hL : 0 ≤ L) (hL' : L ≤ lStar ((blocks j).P.curr))
    (hM : 512 ≤ M) (he : Real.exp 1 ≤ M) (hM₀ : curvatureCost₀ ≤ M) (hM₁ : curvatureCost₁ ≤ M)
    (hT₀ : rotatedTaylorCost₀ ≤ M/8) (hT₁ : rotatedTaylorCost₁ ≤ M/8)
    (hBig : 128*M^10 ≤ ((blocks j).P.curr:ℝ)^(0.0001:ℝ))
    (hBig' : 640 ≤ ((blocks j).P.curr:ℝ)^(0.25:ℝ))
    (hRet : 64 ≤ ((blocks j).P.curr:ℝ)^(0.12:ℝ))
    (hK : 0 ≤ K) (hK' : 3*fineProductVariationConstant K 0.00001 ≤ M) (χ : ℝ → ℝ)
    (hχ : ∀ x, 2 ≤ |x| → χ x=0) (hχ₁ : ∀ x, |x| ≤ 1 → χ x=1)
    (hχB : ∀ x, |χ x| ≤ 1) (hχLip : ∀ x y, |χ x-χ y| ≤ K*|x-y|)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁) (hConst : rationalIntervalConstant M ≤ C₁)
    (hCN : C₀*(C₀+3) ≤ C₁-1)
    (hQ : (Q.card:ℝ) ≤ C₀*((blocks j).P.curr:ℝ)^n₀)
    (hp : (p.natDegree:ℝ) ≤ ((blocks j).P.curr:ℝ)^(0.120:ℝ))
    (hBoundary : (boundary.card:ℝ) ≤ C₀*((blocks j).P.curr:ℝ)^(0.120:ℝ))
    (hν : ∀ q ∈ S, 1 ≤ q.1 ∧ q.1 ≤ D ∧ q.2.den ∣ q.1)
    (hDen : ∀ q ∈ S, ((blocks j).P.curr:ℝ)^γ/C₁ ≤ (q.2.den:ℝ))
    (hLabels : ∀ q ∈ S, q.2 ∈ part.parts.image Prod.fst)
    (hClip : ∀ q ∈ S, ∀ i ∈ part.parts, i.1=q.2 →
      grid (part.lo i) ≤ left q i ∧ right q i ≤ grid (part.hi i)) :
    let P := ((blocks j).P.curr:ℝ)
    let U := ((blocks j).U.curr:ℝ)
    let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
    ∀ geometry : ∀ q ∈ S, ∀ i ∈ part.parts, i.1=q.2 →
      RationalSignedIntervalData u v P U q.1 z (shift q) L M w γ n₀ (left q i) (right q i),
    let F := fun (ν : ℕ) (i : ℚ×ℕ) =>
      if hq : (ν,i.1) ∈ S then
        if hi : i ∈ part.parts then
          let d := geometry (ν,i.1) hq i hi rfl
          rationalIntervalValue u v B χ P U ν z (shift (ν,i.1)) L (left (ν,i.1) i) (right (ν,i.1) i) d.ledger.betaExp
        else 0
      else 0
    (∑ q ∈ S, ∑ i ∈ part.parts.filter (fun i => i.1=q.2), ‖F q.1 i‖)/(D:ℝ) ≤
      C₁^3*P^(-w-0.0002) := by
  classical
  let P := ((blocks j).P.curr:ℝ)
  let U := ((blocks j).U.curr:ℝ)
  let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
  dsimp only
  intro geometry
  let F := fun (ν : ℕ) (i : ℚ×ℕ) =>
    if hq : (ν,i.1) ∈ S then
      if hi : i ∈ part.parts then
        let d := geometry (ν,i.1) hq i hi rfl
        rationalIntervalValue u v B χ P U ν z (shift (ν,i.1)) L (left (ν,i.1) i) (right (ν,i.1) i) d.ledger.betaExp
      else 0
    else 0
  let cost := fun q : ℕ×ℚ => ∑ i ∈ part.parts.filter (fun i => i.1=q.2), ‖F q.1 i‖
  have hP : 1 ≤ P := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hR : 0 ≤ rationalIntervalConstant M := by
    unfold rationalIntervalConstant
    have hS := signedPairConstant_nonneg (show 0 ≤ M by linarith)
    unfold Packet.unitSlope
    positivity
  change (∑ q ∈ S, cost q)/(D:ℝ) ≤ C₁^3*P^(-w-0.0002)
  refine rational_partition_group part hg hgo hg₁ hP hD hC₀ hC₁ hCN hQ hp hBoundary
    hν hDen hLabels F cost (fun _ _ => le_rfl) ?_
  intro q hq i hi hlabel
  have heq : (q.1,i.1)=q := Prod.ext rfl hlabel
  have hqi : (q.1,i.1) ∈ S := heq.symm ▸ hq
  let d := geometry (q.1,i.1) hqi i hi rfl
  have H := quiet_rationalIntervalValue_bound h reg j hquiet hf hf₁ hsmall ht₀ phys hL hL' hM he
    hM₀ hM₁ hT₀ hT₁ hBig hBig' hRet hK hK' χ hχ hχ₁ hχB hχLip d
  rw [show F q.1 i=rationalIntervalValue u v B χ P U q.1 z (shift (q.1,i.1)) L
      (left (q.1,i.1) i) (right (q.1,i.1) i) d.ledger.betaExp by simp only [F,dif_pos hqi,dif_pos hi,d]]
  refine H.trans ?_
  have hClip' := hClip (q.1,i.1) hqi i hi rfl
  exact mul_le_mul (mul_le_mul_of_nonneg_right hConst (by positivity))
    (add_le_add (sub_le_sub hClip'.2 hClip'.1) le_rfl)
    (add_nonneg (sub_nonneg.mpr d.ordered) (by positivity)) (by positivity)

end KAM.III.History
