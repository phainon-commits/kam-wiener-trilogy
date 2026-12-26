import KAM.III.PairQuietSignedPair
import KAM.III.SignedFinePhysical

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Finset Set Polynomial
set_option maxHeartbeats 600000 in
theorem quiet_fine_one {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hquiet : (blocks j).loud=false) (z : Ledger.Point) (hz : Ledger.Domain z)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (ht₀ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32)
    {l r X₀ M δ L K ψ₁ ψ₂ Ce : ℝ} (err : ℤ → ℝ)
    (hlr : l ≤ r) (hCe : 0 ≤ Ce)
    (hM : 512 ≤ M) (he : Real.exp 1 ≤ M) (hM₀ : curvatureCost₀ ≤ M) (hM₁ : curvatureCost₁ ≤ M)
    (hT₀ : rotatedTaylorCost₀ ≤ M/8) (hT₁ : rotatedTaylorCost₁ ≤ M/8)
    (hBig : 128*M^10 ≤ ((blocks j).P.curr:ℝ)^(0.0001:ℝ))
    (hBig' : 640 ≤ ((blocks j).P.curr:ℝ)^(0.25:ℝ))
    (hRet : 64 ≤ ((blocks j).P.curr:ℝ)^(0.12:ℝ))
    (hδ : ((blocks j).U.curr:ℝ)*δ/((blocks j).P.curr:ℝ)^(z.mu/100000) ∈ Icc (1/2:ℝ) 2)
    (hleft : ψ₁ ∈ Icc (1/2:ℝ) 2) (hright : ψ₂ ∈ Icc (1/2:ℝ) 2)
    (hB : ((blocks j).P.curr:ℝ)^z.sExp/M ≤ |-(Real.log ψ₂-Real.log ψ₁)/δ|)
    (hB' : |-(Real.log ψ₂-Real.log ψ₁)/δ| ≤ M*((blocks j).P.curr:ℝ)^z.sExp)
    (hΛ : ((blocks j).P.curr:ℝ)^z.loExp/M ≤ L*δ/((blocks j).U.curr:ℝ))
    (hΛ' : L*δ/((blocks j).U.curr:ℝ) ≤ M*((blocks j).P.curr:ℝ)^z.hiExp)
    (hcoarse : let u := axisPrefix ω f ⌊((blocks j).P.curr:ℝ)^(0.49999:ℝ)⌋₊
      let B := -(Real.log ψ₂-Real.log ψ₁)/δ
      ∀ x ∈ Icc l r, |logCurvature u x-B| ≤ |B|/2)
    (hErr :
      let P := ((blocks j).P.curr:ℝ)
      let U := (blocks j).U.curr
      let ret := h.quiet_physical_returns j hquiet z hz hRet
      let J := ret.orbit.gridLabel U (CF.num hw (uIndex j))
      let s := physicalGrid (U:ℝ) X₀ l r
      ∀ i < ⌊P^z.massExp⌋₊, ∀ j' < ⌊P^z.massExp⌋₊, i ≠ j' →
        ∀ n ∈ s, n+(J i-J j') ∈ s → |err (n+(J i-J j'))-err n| ≤ Ce*P^(-(0.06:ℝ)))
    (hK : 0 ≤ K) (hK' : 3*fineProductVariationConstant K 0.00001 ≤ M) (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0) (hχ₁ : ∀ v, |v| ≤ 1 → χ v = 1)
    (hχB : ∀ v, |χ v| ≤ 1) (hχLip : ∀ v y, |χ v-χ y| ≤ K*|v-y|) :
    let P := ((blocks j).P.curr:ℝ)
    let U := ((blocks j).U.curr:ℝ)
    let H := r-l+P^(-z.countExp)
    let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
    let s := physicalGrid U X₀ l r
    let A := physicalMask χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 1
    let phase := fun n : ℤ => signedPhase L δ (Shell.realLift u) (Shell.realLift u) ((n:ℝ)/U+X₀)
    ‖∑ n ∈ s, (A ((n:ℝ)/U+X₀):ℂ)*signedWave (phase n+err n)‖/U ≤
      1000*(1+signedPairConstant M+2*KAM.II.Packet.unitSlope*Ce)*H*P^(-z.shiftExp) := by
  classical
  let P := ((blocks j).P.curr:ℝ)
  let U := (blocks j).U.curr
  let pU := CF.num hw (uIndex j)
  let H := r-l+P^(-z.countExp)
  let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
  let ret := h.quiet_physical_returns j hquiet z hz hRet
  let J := ret.orbit.gridLabel U pU
  let s := physicalGrid (U:ℝ) X₀ l r
  let grid := fun i : ℤ => (i:ℝ)/(U:ℝ)+X₀
  let A := physicalMask χ u P (U:ℝ) (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 1
  let phase := fun n : ℤ => signedPhase L δ (Shell.realLift u) (Shell.realLift u) (grid n)
  let a := weightedCell s (fun i => A (grid i)) (fun i => phase i+err i)
  let C := 1+signedPairConstant M+2*KAM.II.Packet.unitSlope*Ce
  have hp : 1 ≤ P := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hU : 0 < U := (blocks j).U_valid.1.trans_le (blocks j).U_valid.2
  have hU' : 0 < (U:ℝ) := Nat.cast_pos.mpr hU
  have hmesh := (show ((blocks j).P.curr:ℝ)^(0.5:ℝ) ≤ 2*((blocks j).U.curr:ℝ) from by simpa only [show (0.5:ℝ)=1/2 by norm_num] using (blocks j).half_scale)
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
        have hpair := quiet_signed_fine_pair h reg j hquiet z hz hf hf₁ hsmall ht₀ (l := l') (r := r')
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

set_option maxHeartbeats 600000 in
theorem quiet_fine_physical {ω C t : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hquiet : (blocks j).loud=false) (z : Ledger.Point) (hz : Ledger.Domain z)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (ht₀ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32)
    {l r X₀ Xd M δ L K ψ₁ ψ₂ τ s₀ : ℝ} {B : Strip.Seq}
    (phys : Flow.Physical ((blocks j).U.curr) ω ((blocks j).P.curr) t B)
    (hL : 0 ≤ L) (hL' : L ≤ lStar ((blocks j).P.curr))
    (hlr : l ≤ r)
    (hM : 512 ≤ M) (he : Real.exp 1 ≤ M) (hM₀ : curvatureCost₀ ≤ M) (hM₁ : curvatureCost₁ ≤ M)
    (hT₀ : rotatedTaylorCost₀ ≤ M/8) (hT₁ : rotatedTaylorCost₁ ≤ M/8)
    (hBig : 128*M^10 ≤ ((blocks j).P.curr:ℝ)^(0.0001:ℝ))
    (hBig' : 640 ≤ ((blocks j).P.curr:ℝ)^(0.25:ℝ))
    (hRet : 64 ≤ ((blocks j).P.curr:ℝ)^(0.12:ℝ))
    (hδ : ((blocks j).U.curr:ℝ)*δ/((blocks j).P.curr:ℝ)^(z.mu/100000) ∈ Icc (1/2:ℝ) 2)
    (hleft : ψ₁ ∈ Icc (1/2:ℝ) 2) (hright : ψ₂ ∈ Icc (1/2:ℝ) 2)
    (hB : ((blocks j).P.curr:ℝ)^z.sExp/M ≤ |-(Real.log ψ₂-Real.log ψ₁)/δ|)
    (hB' : |-(Real.log ψ₂-Real.log ψ₁)/δ| ≤ M*((blocks j).P.curr:ℝ)^z.sExp)
    (hΛ : ((blocks j).P.curr:ℝ)^z.loExp/M ≤ L*δ/((blocks j).U.curr:ℝ))
    (hΛ' : L*δ/((blocks j).U.curr:ℝ) ≤ M*((blocks j).P.curr:ℝ)^z.hiExp)
    (hcoarse : let u := axisPrefix ω f ⌊((blocks j).P.curr:ℝ)^(0.49999:ℝ)⌋₊
      let B := -(Real.log ψ₂-Real.log ψ₁)/δ
      ∀ x ∈ Icc l r, |logCurvature u x-B| ≤ |B|/2)
    (hK : 0 ≤ K) (hK' : 3*fineProductVariationConstant K 0.00001 ≤ M) (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0) (hχ₁ : ∀ v, |v| ≤ 1 → χ v = 1)
    (hχB : ∀ v, |χ v| ≤ 1) (hχLip : ∀ v y, |χ v-χ y| ≤ K*|v-y|) :
    let P := ((blocks j).P.curr:ℝ)
    let U := ((blocks j).U.curr:ℝ)
    let H := r-l+P^(-z.countExp)
    let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
    let s := physicalGrid U X₀ l r
    let err := physicalCorrection B L U Xd τ s₀
    let A := physicalMask χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 1
    let phase := fun n : ℤ => signedPhase L δ (Shell.realLift u) (Shell.realLift u) ((n:ℝ)/U+X₀)
    ‖∑ n ∈ s, (A ((n:ℝ)/U+X₀):ℂ)*signedWave (phase n+err n)‖/U ≤
      1000*(1+signedPairConstant M+2*KAM.II.Packet.unitSlope*2)*H*P^(-z.shiftExp) := by
  let P := ((blocks j).P.curr:ℝ)
  let U := (blocks j).U.curr
  let ret := h.quiet_physical_returns j hquiet z hz hRet
  have hP : 1 ≤ P := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hLarge : 16 ≤ P^(0.0001:ℝ) := by
    refine le_trans ?_ hBig
    have H : 1 ≤ M := by linarith
    nlinarith only [one_le_pow₀ H (n := 10)]
  refine quiet_fine_one h reg j hquiet z hz hf hf₁ hsmall ht₀
    (physicalCorrection B L U Xd τ s₀) hlr (by norm_num) hM he hM₀ hM₁ hT₀ hT₁ hBig hBig' hRet
    hδ hleft hright hB hB' hΛ hΛ' hcoarse ?_ hK hK' χ hχ hχ₁ hχB hχLip
  dsimp only
  intro i hi k hk _ n _ _
  exact ret.physical_grid_error phys hz hP hLarge hL hL' hi hk n

end KAM.III.History
