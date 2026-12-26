import KAM.III.ProfileWeights
import KAM.III.RationalReverse
import KAM.III.PairTail

/-! Forward continued-fraction control of the golden cluster. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip

def goldenResidual {ω : ℝ} (u : CF.Pair ω) : ℝ :=
  |u.y-golden*u.x|/((u.Q:ℝ)+golden*(u.q:ℝ))

theorem goldenResidual_step {ω : ℝ} (hw : Irrational ω) (u : CF.Pair ω)
    (hd : u.digit=1) : goldenResidual (u.step hw) = goldenResidual u := by
  have hg : 0 < golden := reverseGolden_properties.1.1
  have hG : golden^2+golden=1 := reverseGolden_properties.2
  have hq : ((u.step hw).q:ℝ)=u.Q := rfl
  have hQ : ((u.step hw).Q:ℝ)=(u.Q:ℝ)+(u.q:ℝ) := by
    change ((u.digit*u.Q+u.q:ℕ):ℝ)=_
    simp [hd]
  have hx : (u.step hw).x=u.y := rfl
  have hy : (u.step hw).y=u.x-u.y := by
    change u.x-(u.digit:ℝ)*u.y=_
    simp [hd]
  unfold goldenResidual
  rw [hq,hQ,hx,hy,
    show u.x-u.y-golden*u.y = -(1+golden)*(u.y-golden*u.x) by
      nlinarith only [congrArg (fun z : ℝ => u.x*z) hG],
    abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 1+golden)]
  rw [show (u.Q:ℝ)+(u.q:ℝ)+golden*(u.Q:ℝ) =
      (1+golden)*((u.Q:ℝ)+golden*(u.q:ℝ)) by
      nlinarith only [congrArg (fun z : ℝ => (u.q:ℝ)*z) hG]]
  exact mul_div_mul_left _ _ (by positivity : 1+golden ≠ 0)

theorem goldenResidual_stable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j k : ℕ)
    (h₁ : h.index j+1 ≤ k) (h₂ : k < h.index (j+1)) :
    goldenResidual (CF.pair hw k) = goldenResidual (CF.pair hw (h.index j+1)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k+1=h.index j+1
    · rw [he]
    have hk : h.index j+1 ≤ k := by omega
    have hkk : k+1 < h.index (j+1) := h₂
    have hord (i : ℕ) : k+1 ≠ h.index i ∧ k+1 ≠ h.index i+1 := by
      by_cases hi : i ≤ j
      · have hh := h.index_mono hi
        omega
      · have hh := h.index_mono (show j+1 ≤ i by omega)
        omega
    have hOrd := h.ordinary (k+1) (by omega) hord
    have hCF := ((CF.regular_recurrence hw).2.2 k).2.1
    have hD : (CF.pair hw k).digit=1 := by
      change CF.den hw (k+1+1) = CF.den hw (k+1)+CF.den hw (k+1-1) at hOrd
      rw [show k+1-1=k by omega] at hOrd
      change CF.den hw (k+1+1) = (CF.pair hw k).digit*CF.den hw (k+1)+CF.den hw k at hCF
      have hh := Nat.add_right_cancel (hCF.symm.trans hOrd)
      have hpos := SparsePairs.den_pos hw (k+1)
      exact Nat.eq_of_mul_eq_mul_right hpos (hh.trans (one_mul _).symm)
    change goldenResidual ((CF.pair hw k).step hw) = _
    rw [goldenResidual_step hw _ hD,ih hk (by omega)]

theorem forward_golden_error {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j : ℕ) :
    let u := CF.pair hw (h.index j+1)
    |u.y/u.x-golden| ≤ 4*((h.Q j:ℝ)/h.U (j+1))^2 := by
  let u := CF.pair hw (h.index j+1)
  let v := CF.pair hw (h.index (j+1)-1)
  let Q : ℝ := h.Q j
  let U : ℝ := h.U (j+1)
  have hg : 0 < golden ∧ golden < 1 := reverseGolden_properties.1
  have hU : 0 < U := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have heQ : (u.Q:ℝ)=Q := rfl
  have hev : (v.Q:ℝ)=U := by
    have hi : h.index (j+1)-1+1=h.index (j+1) := by have := h.separated j; omega
    change (CF.den hw (h.index (j+1)-1+1):ℝ)=_
    rw [hi]; rfl
  have hvx : v.x ≤ 1/U := by
    apply (le_div_iff₀ hU).mpr
    rw [← hev,mul_comm]
    linarith only [v.det,mul_nonneg v.qpos.le v.hy.le]
  have hvr : |v.y-golden*v.x| ≤ v.x := by
    apply abs_le.mpr
    have hyy := mul_le_of_le_one_left v.xp.le hg.2.le
    have hzz := mul_nonneg hg.1.le v.xp.le
    exact ⟨by linarith [v.hy],by linarith [v.hyx]⟩
  have hD : 0 < (u.Q:ℝ)+golden*(u.q:ℝ) :=
    add_pos_of_pos_of_nonneg u.Qpos (mul_nonneg hg.1.le u.qpos.le)
  have H := goldenResidual_stable h j (h.index (j+1)-1)
    (by have := h.separated j; omega) (by have := h.separated j; omega)
  change goldenResidual v=goldenResidual u at H
  have hres : goldenResidual u ≤ 1/U^2 := by
    rw [← H]
    unfold goldenResidual
    have hden : U ≤ (v.Q:ℝ)+golden*(v.q:ℝ) := by
      rw [hev]
      exact le_add_of_nonneg_right (mul_nonneg hg.1.le v.qpos.le)
    calc
      _ ≤ (1/U)/U := (div_le_div_of_nonneg_right (hvr.trans hvx) (hU.le.trans hden)).trans
        (div_le_div_of_nonneg_left (by positivity) hU hden)
      _ = _ := by ring
  have hDcap : (u.Q:ℝ)+golden*(u.q:ℝ) ≤ 2*Q := by
    have hq : (u.q:ℝ) ≤ u.Q := Nat.cast_le.mpr u.hQ
    have hh := mul_le_of_le_one_left u.qpos.le hg.2.le
    linarith only [heQ,hq,hh]
  have hXcap : u.x⁻¹ ≤ 2*Q := by
    have hq : (u.q:ℝ) ≤ u.Q := Nat.cast_le.mpr u.hQ
    have hh := mul_le_mul_of_nonneg_left u.hyx.le u.qpos.le
    apply (inv_le_iff_one_le_mul₀ u.xp).mpr
    have hqx := mul_le_mul_of_nonneg_right hq u.xp.le
    have hd := u.det
    rw [heQ] at hd hqx
    linarith only [hd,hh,hqx]
  have hQ : 0 < Q := heQ ▸ u.Qpos
  have hr : |u.y-golden*u.x| ≤ (1/U^2)*(2*Q) := by
    unfold goldenResidual at hres
    exact ((div_le_iff₀ hD).mp hres).trans (mul_le_mul_of_nonneg_left hDcap (by positivity))
  change |u.y/u.x-golden| ≤ _
  rw [show u.y/u.x-golden=(u.y-golden*u.x)/u.x by field_simp [u.xp.ne'],abs_div,abs_of_pos u.xp,
    div_eq_mul_inv]
  calc
    _ ≤ ((1/U^2)*(2*Q))*(2*Q) := mul_le_mul hr hXcap (inv_nonneg.mpr u.xp.le) (by positivity)
    _ = _ := by ring

end KAM.III.Profile
