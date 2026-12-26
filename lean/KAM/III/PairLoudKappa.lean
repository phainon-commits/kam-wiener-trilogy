import KAM.III.PairLoudEventualScales

noncomputable section
namespace KAM.III.History
open KAM.I Loud LoudPhase Filter

def Realization.loudKappa {ω : ℝ} {hw : Irrational ω} (_h : Realization hw)
    (j : ℕ) (h : (blocks j).loud=true) (A : ℝ) : ℝ :=
  kappa ((blocks j).loudCenters h A) (signedReturn hw (uIndex j))
    (signedReturn hw ((words j).length+(blocks j).wait+1))

theorem Realization.loud_kappa_bounds {ω : ℝ} {hw : Irrational ω} (h : Realization hw)
    (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ j in atTop, ∀ hq : (blocks j).loud=true,
      let U := ((blocks j).U.curr:ℝ)
      let C := 16*(2:ℝ)^(e+dExponent)/A
      |h.loudKappa j hq A| ≤ C*U^(dExponent-1-mu-χ) ∧ |h.loudKappa j hq A| ≤ 1/2 := by
  let s := dExponent-1-mu-χ
  let C := 16*(2:ℝ)^(e+dExponent)/A
  have hs : 0 < -s := neg_pos.mpr parameter_margins.2.2.2.2.1
  have hh := tendsto_atTop.mp ((tendsto_rpow_atTop hs).comp blocks_U_tendsto) (2*C)
  filter_upwards [center_small_eventually A hA,hh] with j hsmall hpow hq
  let b := blocks j
  let d := b.loudCenters hq A
  let U := (b.U.curr:ℝ)
  have hU : 0 < U := Nat.cast_pos.mpr (b.U_valid.1.trans_le b.U_valid.2)
  have hE : 0 < (d.E:ℝ) := Nat.cast_pos.mpr (b.E_valid.1.trans_le b.E_valid.2)
  have hθ : |signedReturn hw (uIndex j)| ≤ 1/(d.P:ℝ) := by
    rw [b.loudCenters_P hq A]
    exact (h.loud_returns j hq).2.2.2.2.2.2.2.2.le
  have hD : 1/(2*(d.E:ℝ)) ≤ |signedReturn hw ((words j).length+b.wait+1)| :=
    (h.loud_returns j hq).2.2.2.2.2.1.1
  obtain ⟨_,_,hc,hc'⟩ := hsmall hq
  have hc'': |1-d.c*d.B| ≤ 2 := abs_le.mpr ⟨by linarith only [hc'],by linarith only [hc]⟩
  have H := kappa_bound d hE hθ hD hc''
  have he := (Loud.Block.loud_E_scale b hq).2
  have hd := (b.loud_D_scale hq).2
  have hv : d.V ≤ d.U := Int.ofNat_le.mpr b.U_valid.2
  have hm := (d.M_scale hA hv rfl).1
  have hb : |h.loudKappa j hq A| ≤ C*U^s := by
    refine H.trans ?_
    have hEU : 0 ≤ (d.E:ℝ) := hE.le
    have hDU : 0 ≤ (d.D:ℝ) := by exact_mod_cast d.Dpos.le
    have hMU : 0 < (d.M:ℝ) := by exact_mod_cast d.Mpos
    change (d.E:ℝ) ≤ 2*(2:ℝ)^e*U^e at he
    change (d.D:ℝ) ≤ (2:ℝ)^dExponent*U^dExponent at hd
    change A*U^(1+χ) ≤ (d.M:ℝ) at hm
    change 8*(d.E:ℝ)*d.D/(U*d.M) ≤ _
    calc
      _ ≤ (8*(2*(2:ℝ)^e*U^e)*((2:ℝ)^dExponent*U^dExponent))/(U*d.M) :=
        div_le_div_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left he (by norm_num)) hd hDU (by positivity)) (by positivity)
      _ ≤ (8*(2*(2:ℝ)^e*U^e)*((2:ℝ)^dExponent*U^dExponent))/(U*(A*U^(1+χ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hm hU.le)
      _ = _ := by
        rw [show 8*(2*(2:ℝ)^e*U^e)*((2:ℝ)^dExponent*U^dExponent)=
          16*((2:ℝ)^e*(2:ℝ)^dExponent)*(U^e*U^dExponent) by ring,
          ← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_add hU,
          show U*(A*U^(1+χ))=A*(U^(1:ℝ)*U^(1+χ)) by rw [Real.rpow_one]; ring,
          ← Real.rpow_add hU,mul_div_mul_comm,← Real.rpow_sub hU]
        congr 2
        dsimp [s,e]
        ring
  refine ⟨hb,hb.trans ?_⟩
  change 2*C ≤ U^(-s) at hpow
  rw [← neg_neg s,Real.rpow_neg hU.le,← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hU _)).mpr (by linarith only [hpow])

end KAM.III.History
