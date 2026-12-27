import KAM.Supplement.AnglePhysical
import KAM.Supplement.ExtendNear
import KAM.III.RationalActualGroup
import KAM.III.RationalSignedPair

/-! Right-hand rational near law for the bounded-delay pairs. -/
noncomputable section
namespace KAM.III
open Finset

theorem rational_actual_small_labelR {ω : ℝ} {hw : Irrational ω} (d : ReadyPairs hw) (j : ℕ)
    {q : ℚ} (hLarge : 16 ≤ (d.P (j+1):ℝ)^(0.30:ℝ))
    (hq : (q.den:ℝ) ≤ (d.P (j+1):ℝ)^(0.00972:ℝ))
    (hU : (d.P (j+1):ℝ)^(0.5:ℝ) ≤ 2*(d.U (j+1):ℝ)) :
    1/(8*(q.den:ℝ)^2) ≤ |(q:ℝ)-(d.P (j+1):ℝ)/(d.U (j+1):ℝ)| := by
  let P := (d.P (j+1):ℝ)
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hp := zero_lt_one.trans_le hP
  have hq₂ : (q.den:ℝ)^2 ≤ P^(0.01944:ℝ) := by
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2).trans_eq
      (by rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]; norm_num)
  have hQ := d.previous_Q j
  have hBound : 16*(q.den:ℝ)^2*(d.Q j:ℝ) ≤ P^(0.5:ℝ) := calc
    _ ≤ 16*P^(0.01944:ℝ)*P^(0.167775:ℝ) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hq₂ (by norm_num)) hQ (by positivity) (by positivity)
    _ ≤ P^(0.30:ℝ)*P^(0.01944:ℝ)*P^(0.167775:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLarge (by positivity)) (by positivity)
    _ ≤ _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp]; exact pow_order hP (by norm_num)
  have hSize : 8*(q.den:ℝ)^2*(d.Q j:ℝ) ≤ (d.U (j+1):ℝ) := by
    linarith only [hBound.trans hU,show 16*(q.den:ℝ)^2*(d.Q j:ℝ)=2*(8*(q.den:ℝ)^2*(d.Q j:ℝ)) by ring]
  have hRat : (q:ℝ)=(q.num:ℝ)/(q.den:ℝ) := by
    nth_rw 1 [← Rat.num_div_den q]
    push_cast
    rfl
  rw [hRat]
  exact d.small_label_distanceR j q.den_pos q.num hSize

end KAM.III

namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Finset Set

set_option maxHeartbeats 600000 in
theorem rational_signed_intervalR {ω C t : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ) (q : Ledger.Point) (hq : Ledger.Domain q)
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
  have H := signed_fine_physicalR h reg j q hq hf hf₁ hsmall ht₀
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

namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Finset Set Polynomial

set_option maxHeartbeats 600000 in
theorem rationalIntervalValue_boundR {ω C t : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (ht₀ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32)
    {v B : Strip.Seq} {ν z s L M w γ n₀ a b K : ℝ}
    (phys : Flow.Physical (h.U (j+1)) ω (h.P (j+1)) t B)
    (hL : 0 ≤ L) (hL' : L ≤ lStar (h.P (j+1)))
    (hM : 512 ≤ M) (he : Real.exp 1 ≤ M) (hM₀ : curvatureCost₀ ≤ M) (hM₁ : curvatureCost₁ ≤ M)
    (hT₀ : rotatedTaylorCost₀ ≤ M/8) (hT₁ : rotatedTaylorCost₁ ≤ M/8)
    (hBig : 128*M^10 ≤ (h.P (j+1):ℝ)^(0.0001:ℝ))
    (hBig' : 640 ≤ (h.P (j+1):ℝ)^(0.25:ℝ))
    (hRet : 64 ≤ (h.P (j+1):ℝ)^(0.12:ℝ))
    (hK : 0 ≤ K) (hK' : 3*fineProductVariationConstant K 0.00001 ≤ M) (χ : ℝ → ℝ)
    (hχ : ∀ x, 2 ≤ |x| → χ x=0) (hχ₁ : ∀ x, |x| ≤ 1 → χ x=1)
    (hχB : ∀ x, |χ x| ≤ 1) (hχLip : ∀ x y, |χ x-χ y| ≤ K*|x-y|) :
    let P := (h.P (j+1):ℝ)
    let U := (h.U (j+1):ℝ)
    let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
    ∀ d : RationalSignedIntervalData u v P U ν z s L M w γ n₀ a b,
      ‖rationalIntervalValue u v B χ P U ν z s L a b d.ledger.betaExp‖ ≤
        rationalIntervalConstant M*P^(-(w-γ+0.0002))*(b-a+P^(-(0.1205+n₀))) := by
  let P := (h.P (j+1):ℝ)
  let U := (h.U (j+1):ℝ)
  let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
  dsimp only
  intro d
  let g : SignedNearCoordinates v U ν z s := ⟨ν/U,rfl⟩
  have hU : 0 < U := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have H := rational_signed_intervalR h reg j d.ledger d.domain hf hf₁ hsmall ht₀ g d.lag phys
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

end KAM.III

namespace KAM.III
open Classical Filter KAM.I KAM.I.Strip

theorem rational_near_lawR {ω C K Creg : ℝ} {hw : Irrational ω}
    (d : ReadyPairs hw) (reg : Shell.Regime ω 2 d.γ Creg r) (hC : 1 ≤ C) (hK : 1 ≤ K) :
    Cells.NearLawR d C K Creg := by
  obtain ⟨Kχ,hKχ,hχB,hχD,hχLip⟩ := rationalCutoff_analytic_data
  let a := rational_near_parameters C K Kχ
  have hReady := (Flow.next_topR d).eventually (rational_near_ready_late C K Kχ hC)
  have hP := (Flow.next_topR d).eventually (eventually_gt_atTop (1:ℝ))
  unfold Cells.NearLawR
  filter_upwards [hReady,hP] with j hR hp
  intro L ell t u v Jt Jd scale actualR slow
  let ready : RationalNearReady (d.P (j+1)) C K Kχ a := Classical.choice hR
  have hU₂ : (d.P (j+1):ℝ) ≤ 2*(d.U (j+1):ℝ)^2 := by exact_mod_cast (d.P_bounds (j+1)).2
  have hlaw : RationalLabelLaw (d.P (j+1)) (d.U (j+1)) :=
    fun _ hq => rational_actual_small_labelR d j ready.labels hq scale.mesh_lo
  have hL' := (rational_pair_carrier_bounds scale hp).2.1
  obtain ⟨F,hu,hf,hf₁,hs,ht⟩ := slow
  subst u
  have hlaw' : RationalIntervalLaw (axisPrefix ω F ⌊(d.P (j+1):ℝ)^(0.49999:ℝ)⌋₊)
      v Jd (d.P (j+1)) (d.U (j+1)) L a.M rationalCutoff := by
    intro ν z s w γ n₀ a₀ b₀ data
    exact rationalIntervalValue_boundR d reg j hf hf₁ hs ht actualR.physical
      (Nat.cast_nonneg L) hL' ready.M_lo ready.interval_e ready.interval_c₀ ready.interval_c₁
      ready.interval_t₀ ready.interval_t₁ ready.interval_late ready.interval_late₁ ready.interval_ret
      hKχ ready.interval_var rationalCutoff (fun _ => rationalCutoff_zero) (fun _ => rationalCutoff_one)
      hχB hχLip data
  exact rational_signed_pair scale actualR hp hU₂ ready (zero_le_one.trans hK) hKχ hχB hχD hlaw hlaw'

end KAM.III
