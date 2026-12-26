import KAM.III.SignedSparseReturn
import KAM.III.LedgerSignedScale

noncomputable section
namespace KAM.III
open KAM.I

structure PhysicalReturns (ω P : ℝ) (U : ℕ) (pU : ℤ) (x : Ledger.Point) where
  orbit : NearOrbit ω (P^(x.widthExp+x.massExp)) (4*P^x.returnExp) ⌊P^x.massExp⌋₊
  centered : ∀ i < ⌊P^x.massExp⌋₊, |(orbit.gridLabel U pU i:ℝ)/U| ≤ 6*P^(-x.widthExp)
  inside : 6*P^(-x.widthExp) < 1/2
  separated : ∀ i < ⌊P^x.massExp⌋₊, ∀ j < ⌊P^x.massExp⌋₊, i ≠ j →
    let θ := (orbit.gridLabel U pU i:ℝ)/U-(orbit.gridLabel U pU j:ℝ)/U
    (cellDistance i j:ℝ)/(4*P^(x.widthExp+x.massExp)) ≤ |θ| ∧
    |θ| ≤ 7*(cellDistance i j:ℝ)/P^(x.widthExp+x.massExp)
  angle : ∀ i < ⌊P^x.massExp⌋₊, ∀ j < ⌊P^x.massExp⌋₊,
    let θ := (orbit.gridLabel U pU i:ℝ)/U-(orbit.gridLabel U pU j:ℝ)/U
    |θ-(((orbit.lag i-orbit.lag j:ℤ):ℝ)*ω-(orbit.winding i-orbit.winding j:ℤ))| ≤
      16*P^(x.returnExp-1.5)
  lag_pair : ∀ i < ⌊P^x.massExp⌋₊, ∀ j < ⌊P^x.massExp⌋₊,
    |((orbit.lag i-orbit.lag j:ℤ):ℝ)| ≤ 8*P^x.returnExp

namespace SparsePairs
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)

def physical_returns (j : ℕ) (x : Ledger.Point) (hx : Ledger.Domain x)
    (hlarge : 64 ≤ (h.P (j+1):ℝ)^(0.12:ℝ)) :
    PhysicalReturns ω (h.P (j+1)) (h.U (j+1)) (CF.num hw (h.index (j+1))) x := by
  let P := (h.P (j+1):ℝ)
  let U := h.U (j+1)
  let pU := CF.num hw (h.index (j+1))
  let S := P^(x.widthExp+x.massExp)
  let N := ⌊P^x.massExp⌋₊
  have hb := Ledger.signed_bounds hx
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (den_pos hw _)
  have hp := zero_lt_one.trans_le hP
  have hU : 0 < U := den_pos hw _
  have hwide : (0.12:ℝ) ≤ x.widthExp := by linarith [hb.density,hb.count_width]
  have hmass := hb.mass_pos
  have hS : 2 ≤ S := (show (2:ℝ) ≤ 64 by norm_num).trans (hlarge.trans
    (pow_order hP (show (0.12:ℝ) ≤ x.widthExp+x.massExp by linarith)))
  have hSp : 0 < S := by linarith
  have hP64 : 64 ≤ P := hlarge.trans (by
    simpa only [Real.rpow_one] using pow_order hP (by norm_num : (0.12:ℝ) ≤ 1))
  have hU' : S ≤ U := by
    have H := (h.U_square_comparison (j+1)).2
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
    change P^(0.5:ℝ) ≤ 2*(U:ℝ) at H
    linarith
  let a := h.nearOrbit_ledger j x hS hU'
  have he := h.grid_frequency_error (j+1)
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

end SparsePairs
end KAM.III
