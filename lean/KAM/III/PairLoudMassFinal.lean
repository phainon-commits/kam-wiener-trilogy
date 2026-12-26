import KAM.III.PairLoudAmplitudeReady

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter Set Finset
namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

theorem length_lower (i : ProfileIndex hw A) : i.u^lengthPower/2 ≤ i.p.tune.L := by
  rw [i.lift.lnum]
  exact (blocks i.j).carrier_power_bounds.1.trans (Nat.cast_le.mpr i.lift.lowu.le)

theorem eta_pos (i : ProfileIndex hw A) : 0 < i.p.eta :=
  div_pos i.slope_pos (mul_pos i.p.tune.Upos i.p.tune.Ratiopos)

theorem stationary_scales (hA : 1 ≤ A) {ε R₀ M : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ProfileIndex hw A in scales hw A,
      i.p.eta < ε ∧ Real.exp i.p.eta ≤ 11/10 ∧
      R₀ ≤ i.p.tune.L*i.p.eta/i.u ∧ M ≤ i.p.tune.L/(i.p.cells.P:ℝ)*i.p.eta := by
  have hA' := zero_lt_one.trans_le hA
  have hLg : 0 < Real.log (11/10:ℝ) := Real.log_pos (by norm_num)
  have hR := ((tendsto_rpow_atTop (show 0 < lengthPower-0.018-1 by norm_num [lengthPower,l₀,alpha])).comp
    (grow (hw:=hw) (A:=A))).const_mul_atTop (show 0 < loudSlopeLower/(6*A) by positivity [loud_slope_constants.1])
  have hN := ((tendsto_rpow_atTop (show 0 < lengthPower-0.018-2 by norm_num [lengthPower,l₀,alpha])).comp
    (grow (hw:=hw) (A:=A))).const_mul_atTop (show 0 < loudSlopeLower/(12*A) by positivity [loud_slope_constants.1])
  filter_upwards [eta_small (hw:=hw) hA (show 0 < ε/2 by positivity),eta_small (hw:=hw) hA hLg,
    hR.eventually (eventually_ge_atTop R₀),hN.eventually (eventually_ge_atTop M),pos (hw:=hw) (A:=A)]
    with i hη hη' hR hN hu
  have hP : 0 < (i.p.cells.P:ℝ) := by exact_mod_cast i.p.cells.Ppos
  have hP' : (i.p.cells.P:ℝ) ≤ 2*i.u^2 := by
    rw [i.lift.center,(blocks i.j).loudCenters_P]
    exact (blocks i.j).P_le_twice_square
  have hProd := mul_le_mul i.length_lower i.lift.etaLower
    (by positivity [loud_slope_constants.1]) i.p.tune.Lpos.le
  refine ⟨hη.trans_lt (by linarith only [hε]),(Real.exp_monotone hη').trans_eq
    (Real.exp_log (by norm_num)),hR.trans ?_,hN.trans ?_⟩
  · change loudSlopeLower/(6*A)*i.u^(lengthPower-0.018-1) ≤ _
    rw [sub_eq_add_neg,sub_eq_add_neg,Real.rpow_add hu,Real.rpow_add hu,Real.rpow_neg_one,le_div_iff₀ hu]
    exact (le_of_eq (by field_simp; ring)).trans hProd
  · change loudSlopeLower/(12*A)*i.u^(lengthPower-0.018-2) ≤ _
    rw [show i.p.tune.L/(i.p.cells.P:ℝ)*i.p.eta =
        (i.p.tune.L*i.p.eta)/(i.p.cells.P:ℝ) by ring,le_div_iff₀ hP]
    refine (mul_le_mul_of_nonneg_left hP' (by positivity [loud_slope_constants.1])).trans ?_
    have hPow : i.u^(lengthPower-0.018-2)*i.u^2 = i.u^lengthPower*i.u^(-0.018:ℝ) := by
      rw [← Real.rpow_two i.u,← Real.rpow_add hu,← Real.rpow_add hu]
      congr 1
      ring
    calc
      _ = loudSlopeLower/(6*A)*(i.u^(lengthPower-0.018-2)*i.u^2) := by ring
      _ = (i.u^lengthPower/2)*(loudSlopeLower/(3*A)*i.u^(-0.018:ℝ)) := by rw [hPow]; ring
      _ ≤ _ := hProd

theorem mass_scale (hA : 1 ≤ A) (i : ProfileIndex hw A) :
    let c := Real.sqrt (loudSlopeLower/(6*A))/(2*(2:ℝ)^delta)
    c*((blocks i.j).P.curr:ℝ)^delta ≤
      Real.sqrt (i.p.tune.L*i.p.eta*i.u)/(i.p.cells.P:ℝ) := by
  intro c
  have hu : 0 < i.u := Nat.cast_pos.mpr ((blocks i.j).U_valid.1.trans_le (blocks i.j).U_valid.2)
  have hP : 0 < (i.p.cells.P:ℝ) := by exact_mod_cast i.p.cells.Ppos
  have hP_eq : (i.p.cells.P:ℝ)=((blocks i.j).P.curr:ℝ) := by
    rw [i.lift.center,(blocks i.j).loudCenters_P]
    push_cast
    rfl
  have hP' : ((blocks i.j).P.curr:ℝ) ≤ 2*i.u^2 := (blocks i.j).P_le_twice_square
  have hδ : 0 ≤ delta := by norm_num [delta,alpha]
  have hPow := Real.rpow_le_rpow (Nat.cast_nonneg _) hP' hδ
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_two,← Real.rpow_mul hu.le] at hPow
  have hProd := mul_le_mul_of_nonneg_right (mul_le_mul i.length_lower i.lift.etaLower
    (by positivity [loud_slope_constants.1]) i.p.tune.Lpos.le) hu.le
  have hR : loudSlopeLower/(6*A)*i.u^(lengthPower-0.018+1) ≤ i.p.tune.L*i.p.eta*i.u := by
    rw [sub_eq_add_neg,Real.rpow_add hu,Real.rpow_add hu,Real.rpow_one]
    exact (le_of_eq (by ring)).trans hProd
  have hS := Real.sqrt_le_sqrt hR
  rw [Real.sqrt_mul (by positivity [loud_slope_constants.1]),
    Real.sqrt_eq_rpow (i.u^(lengthPower-0.018+1)),← Real.rpow_mul hu.le] at hS
  apply (le_div_iff₀ hP).mpr
  rw [hP_eq]
  have hCP : 0 ≤ c := by dsimp [c]; positivity
  have H := mul_le_mul (mul_le_mul_of_nonneg_left hPow hCP) hP' (Nat.cast_nonneg _) (by positivity)
  refine H.trans ((le_of_eq ?_).trans hS)
  dsimp [c]
  rw [show (lengthPower-0.018+1)*(1/2)=2*delta+2 by linarith only [critical_fast.2.2],
    Real.rpow_add hu,Real.rpow_two]
  field_simp [show (2:ℝ)^delta ≠ 0 by positivity]

theorem loud_mass_eventually (h : Realization hw) (hA : 1 ≤ A) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ i : ProfileIndex hw A in scales hw A,
      ∃ s : Fin 4, ∃ S : Finset ℤ, (∀ j ∈ S, |(j:ℝ)-i.lift.L| ≤ (i.lift.L:ℝ)/10 ∧
        ((blocks i.j).P.curr:ℤ) ∣ j) ∧
      m*((blocks i.j).P.curr:ℝ)^delta ≤
        ∑ j ∈ S, ‖KAM.III.Profile.unitCoeff
          (fun x => KAM.I.Strip.wave (i.lift.L:ℤ) (i.H (switchPairs s).1 (switchPairs s).2 x)) j‖ := by
  obtain ⟨M,hM,hAmp⟩ := alignedAmplitude_eventually h hA
  obtain ⟨ε,R₀,hε,hR₀,hRows⟩ := common_amplitude_rows (M:=M) plateauMass_pos
  let c := Real.sqrt (loudSlopeLower/(6*A))/(2*(2:ℝ)^delta)
  let m := (plateauMass/8)*(0.52-0.43)/8*c
  refine ⟨m,by dsimp [m,c]; positivity [plateauMass_pos,loud_slope_constants.1],?_⟩
  filter_upwards [hAmp,stationary_scales (hw:=hw) hA (R₀:=R₀) (M:=2/(0.52-0.43)) hε] with i hAmp hScale
  have hU : (0:ℝ) < i.u := Nat.cast_pos.mpr ((blocks i.j).U_valid.1.trans_le (blocks i.j).U_valid.2)
  have hu : i.p.tune.U=i.u := by rw [i.p.alignU,i.lift.center]; rfl
  have hN : 2 ≤ i.p.tune.L/(i.p.cells.P:ℝ)*i.p.eta*(0.52-0.43) := by
    have H := (div_le_iff₀ (by norm_num : (0:ℝ) < 0.52-0.43)).mp hScale.2.2.2
    exact H
  obtain ⟨S,s,hS,hMass⟩ := hRows (F:=i.alignedAmplitude) (rows:=i.rowCoeffs)
    (U:=i.p.tune.U) (L:=i.p.tune.L) (P:=(i.p.cells.P:ℝ)) (η:=i.p.eta) (by norm_num : (0:ℝ) ≤ 0.43) (by norm_num : (0.43:ℝ) < 0.52)
    (by norm_num : (0.52:ℝ) ≤ 1) (by rw [hu]; exact hU) i.p.tune.Lpos (by exact_mod_cast i.p.cells.Ppos)
    i.eta_pos hScale.1 hScale.2.1 (by rw [hu]; exact hScale.2.2.1) hN hAmp.1 hAmp.2.1 hAmp.2.2.1 hAmp.2.2.2
  let J : Finset ℤ := S.image (fun l => l*i.p.cells.P)
  have hP' : (i.p.cells.P:ℤ) ≠ 0 := i.p.cells.Ppos.ne'
  have hP : i.p.cells.P=((blocks i.j).P.curr:ℤ) := by
    rw [i.lift.center,(blocks i.j).loudCenters_P]
  refine ⟨s,J,?_,?_⟩
  · intro j hj
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    refine ⟨?_,?_⟩
    · simpa only [← i.lift.lnum,Int.cast_mul] using hS l hl
    · exact ⟨l,by rw [← hP,mul_comm]⟩
  · rw [sum_image (fun a _ b _ hab => mul_right_cancel₀ hP' hab)]
    apply le_trans _ hMass
    rw [hu]
    unfold m
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mass_scale hA i) (by positivity [plateauMass_pos])

end ProfileIndex
end KAM.III.History.LoudPhase
