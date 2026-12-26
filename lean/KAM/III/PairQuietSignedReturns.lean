import KAM.III.SignedPhysicalReturns
import KAM.III.PairQuietReturns

noncomputable section
namespace KAM.III.History
open KAM.I

theorem Realization.grid_frequency_error {ω : ℝ} {hw : Irrational ω} (h : Realization hw) (j : ℕ) :
    |(CF.num hw (uIndex j):ℝ)/((blocks j).U.curr:ℝ)-ω| ≤
      2*((blocks j).P.curr:ℝ)^(-(1.5:ℝ)) := by
  let a := CF.pair hw (uIndex j)
  let P := ((blocks j).P.curr:ℝ)
  let U := ((blocks j).U.curr:ℝ)
  have hU : 0 < U := Nat.cast_pos.mpr ((blocks j).U_valid.1.trans_le (blocks j).U_valid.2)
  have hP : 0 < P := Nat.cast_pos.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hq : (a.q:ℝ)=U := congrArg (fun k : ℕ => (k:ℝ)) (show a.q=(blocks j).U.curr from (h.U j).symm)
  have hp : (a.Q:ℝ)=P := congrArg (fun k : ℕ => (k:ℝ)) (show a.Q=(blocks j).P.curr from (h.P j).symm)
  have hS : P^(1/2:ℝ) ≤ 2*U := (blocks j).half_scale
  have hE := PairError_left a
  rw [hq,hp] at hE
  change |(a.p:ℝ)/U-ω| ≤ _
  rw [show (a.p:ℝ)/U-ω=((a.p:ℝ)-U*ω)/U by field_simp [hU.ne'],
    abs_div,abs_of_pos hU,abs_sub_comm]
  have h₁ : P^(1.5:ℝ) ≤ 2*(U*P) := by
    rw [show (1.5:ℝ)=1/2+1 by norm_num,Real.rpow_add hP,Real.rpow_one]
    exact (mul_le_mul_of_nonneg_right hS hP.le).trans_eq (by ring)
  calc
    _ ≤ (1/P)/U := div_le_div_of_nonneg_right hE.le hU.le
    _ = 2*(1/(2*(U*P))) := by field_simp
    _ ≤ _ := by
      rw [Real.rpow_neg hP.le,← one_div]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hP _) h₁) (by norm_num)

noncomputable def Realization.quiet_orbit_ledger {ω : ℝ} {hw : Irrational ω} (h : Realization hw)
    (j : ℕ) (hq : (blocks j).loud=false) (x : Ledger.Point) (hx : Ledger.Domain x)
    (hS : 2 ≤ ((blocks j).P.curr:ℝ)^(x.widthExp+x.massExp))
    (hU : ((blocks j).P.curr:ℝ)^(x.widthExp+x.massExp) ≤ (blocks j).U.curr) :
    NearOrbit ω (((blocks j).P.curr:ℝ)^(x.widthExp+x.massExp))
      (4*((blocks j).P.curr:ℝ)^x.returnExp) ⌊((blocks j).P.curr:ℝ)^x.massExp⌋₊ := by
  let P := ((blocks j).P.curr:ℝ)
  let S := P^(x.widthExp+x.massExp)
  have hP : 1 ≤ P := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hb := Ledger.signed_bounds hx
  have he : (0.005:ℝ) < x.widthExp+x.massExp := by linarith only [hb.return_density,hb.density,hb.count_width,hb.mass_pos]
  have hp : 1 < P := by
    by_contra! H
    have H' : P=1 := le_antisymm H hP
    have h : 2 ≤ P^(x.widthExp+x.massExp) := hS
    rw [H',Real.one_rpow] at h
    norm_num at h
  have hs : ((blocks j).before.curr:ℝ)<S :=
    (blocks j).previous_bound.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hp he)
  let a := Classical.choice (h.quiet_nearOrbit j hq hs hU ⌊P^x.massExp⌋₊)
  have hSr : S ≤ P^x.returnExp := Real.rpow_le_rpow_of_exponent_le hP x.width_return
  have hBig : 2*S ≤ 4*P^x.returnExp := by
    linarith only [hSr,Real.rpow_nonneg (zero_le_one.trans hP) x.returnExp]
  exact ⟨a.lag,a.winding,fun i hi => (a.lag_bound i hi).trans hBig,
    a.size_bound,a.separation_lo,a.separation_hi⟩

noncomputable def Realization.quiet_physical_returns {ω : ℝ} {hw : Irrational ω} (h : Realization hw)
    (j : ℕ) (hq : (blocks j).loud=false) (x : Ledger.Point) (hx : Ledger.Domain x)
    (hlarge : 64 ≤ ((blocks j).P.curr:ℝ)^(0.12:ℝ)) :
    PhysicalReturns ω ((blocks j).P.curr) ((blocks j).U.curr) (CF.num hw (uIndex j)) x := by
  let P := ((blocks j).P.curr:ℝ)
  let U := (blocks j).U.curr
  let pU := CF.num hw (uIndex j)
  let S := P^(x.widthExp+x.massExp)
  let N := ⌊P^x.massExp⌋₊
  have hb := Ledger.signed_bounds hx
  have hP : 1 ≤ P := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hp := zero_lt_one.trans_le hP
  have hU : 0 < U := (blocks j).U_valid.1.trans_le (blocks j).U_valid.2
  have hwide : (0.12:ℝ) ≤ x.widthExp := by linarith [hb.density,hb.count_width]
  have hmass := hb.mass_pos
  have hS : 2 ≤ S := (show (2:ℝ) ≤ 64 by norm_num).trans (hlarge.trans
    (pow_order hP (show (0.12:ℝ) ≤ x.widthExp+x.massExp by linarith)))
  have hSp : 0 < S := by linarith
  have hP64 : 64 ≤ P := hlarge.trans (by
    simpa only [Real.rpow_one] using pow_order hP (by norm_num : (0.12:ℝ) ≤ 1))
  have hU' : S ≤ U := by
    have H := (blocks j).half_scale
    have Hb : 2*S ≤ P^(0.5:ℝ) := by
      calc
        _ ≤ P^(0.12:ℝ)*S := mul_le_mul_of_nonneg_right (by linarith [hlarge]) hSp.le
        _ = P^(0.12+x.widthExp+x.massExp) := by
          dsimp [S]
          rw [← Real.rpow_add hp]
          congr 1
          ring
        _ ≤ _ := pow_order hP (by linarith [hb.return_density,hb.return_hi])
    change S ≤ (U:ℝ)
    have H : P^(0.5:ℝ) ≤ 2*(U:ℝ) := by simpa only [show (0.5:ℝ)=1/2 by norm_num] using H
    linarith
  let a := h.quiet_orbit_ledger j hq x hx hS hU'
  have he := h.grid_frequency_error j
  have he' : (4*P^x.returnExp)*(2*P^(-(1.5:ℝ))) ≤ 1/(8*S) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hSp)).2
    have heq : (4*P^x.returnExp)*(2*P^(-(1.5:ℝ)))*(8*S) =
        64*P^(x.returnExp-1.5+(x.widthExp+x.massExp)) := by
      dsimp [S]
      calc
        _ = 64*((P^x.returnExp*P^(-(1.5:ℝ)))*P^(x.widthExp+x.massExp)) := by ring
        _ = _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp]; rfl
    rw [heq]
    have HT := pow_order hP (b := -1) (show x.returnExp-1.5+(x.widthExp+x.massExp) ≤ -1 by
      linarith [hb.return_density,hb.return_hi])
    refine (mul_le_mul_of_nonneg_left HT (by norm_num)).trans ?_
    rw [Real.rpow_neg_one]
    exact (mul_le_mul_of_nonneg_right hP64 (inv_nonneg.mpr hp.le)).trans_eq (mul_inv_cancel₀ hp.ne')
  have H := a.gridLabel_bounds hU pU hSp he he'
  have hN (i : ℕ) (hi : i < N) : |(a.gridLabel U pU i:ℝ)/U| ≤ 6*P^(-x.widthExp) := by
    have hb := Nat.floor_le (pow_pos_of_large hP x.massExp).le
    have hb₀ := H.1 i hi
    refine hb₀.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num))
      hSp.le).trans_eq ?_)
    dsimp [S]
    rw [mul_div_assoc,← Real.rpow_sub hp]
    congr 2
    ring
  have hinside : 6*P^(-x.widthExp) < 1/2 := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv]
    apply (div_lt_iff₀ (pow_pos_of_large hP _)).2
    linarith [hlarge.trans (pow_order hP hwide)]
  have hL (i : ℕ) (hi : i < N) : |(a.lag i:ℝ)| ≤ 4*P^x.returnExp := a.lag_bound i hi
  have hlag (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < N) :
      |((a.lag i-a.lag j:ℤ):ℝ)| ≤ 8*P^x.returnExp := by
    rw [Int.cast_sub]
    exact (abs_sub _ _).trans ((add_le_add (hL i hi) (hL j hj)).trans_eq (by ring))
  refine ⟨a,hN,hinside,H.2,?_,hlag⟩
  intro i hi k hk
  rw [a.gridLabel_real hU,a.gridLabel_real hU,Int.cast_sub,Int.cast_sub]
  have heq :
      (a.lag i:ℝ)*((pU:ℝ)/U)-a.winding i-((a.lag k:ℝ)*((pU:ℝ)/U)-a.winding k)-
        (((a.lag i:ℝ)-(a.lag k:ℝ))*ω-((a.winding i:ℝ)-(a.winding k:ℝ))) =
      ((a.lag i:ℝ)-(a.lag k:ℝ))*((pU:ℝ)/U-ω) := by ring
  dsimp only
  rw [heq,abs_mul]
  have hl := hlag i hi k hk
  rw [Int.cast_sub] at hl
  calc
    _ ≤ (8*P^x.returnExp)*(2*P^(-(1.5:ℝ))) :=
      mul_le_mul hl he (abs_nonneg _) (by positivity)
    _ = 16*(P^x.returnExp*P^(-(1.5:ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hp]; rfl


end KAM.III.History
