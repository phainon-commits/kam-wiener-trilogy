import KAM.Supplement.DelayedGeometry
import KAM.III.ProfileLateRows

/-! Golden cluster control for paired jumps after a finite prefix. -/
noncomputable section
namespace KAM.III.ReadyPairs
open KAM.I KAM.I.Strip KAM.II KAM.III.Profile

theorem delayed_Q_squared {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) (j : ℕ) :
    (h.Q j:ℝ)^2 ≤ h.U (j+1) := by
  let U : ℝ := h.U (j+1)
  let Q : ℝ := h.Q j
  have hU : 0 < U := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hQ₁ : 1 ≤ Q := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hQ := zero_lt_one.trans_le hQ₁
  have hPQ : (h.P j:ℝ) ≤ Q := Nat.cast_le.mpr (den_mono hw (Nat.le_succ _))
  have hH : h.H ≤ Q^(0.01:ℝ) := (h.H_small j).trans
    ((Real.rpow_le_rpow (Nat.cast_nonneg _) hPQ (by norm_num : (0:ℝ) ≤ 0.0000001)).trans
      (Real.rpow_le_rpow_of_exponent_le hQ₁ (by norm_num)))
  have H : U^(4-r) ≤ Q^(-(3:ℝ)) := by
    calc
      _ ≤ h.H*Q^(2-r) := h.delay_eq j
      _ ≤ Q^(0.01:ℝ)*Q^(2-r) := mul_le_mul_of_nonneg_right hH (by positivity)
      _ = _ := by rw [← Real.rpow_add hQ]; norm_num [r]
  rw [show 4-r= -(1.01:ℝ) by norm_num [r], Real.rpow_neg hU.le, Real.rpow_neg hQ.le] at H
  have H' := (inv_le_inv₀ (Real.rpow_pos_of_pos hU _) (Real.rpow_pos_of_pos hQ _)).mp H
  have H'' := Real.rpow_le_rpow (by positivity : 0 ≤ Q^(3:ℝ)) H'
    (by norm_num : 0 ≤ (1/1.01:ℝ))
  rw [← Real.rpow_mul hQ.le,← Real.rpow_mul hU.le,
    show (1.01:ℝ)*(1/1.01)=1 by norm_num,Real.rpow_one] at H''
  rw [← Real.rpow_two]
  exact (Real.rpow_le_rpow_of_exponent_le hQ₁ (by norm_num)).trans H''

theorem goldenResidual_stable {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) (j k : ℕ)
    (h₁ : h.index j+1 ≤ k) (h₂ : k < h.index (j+1)) :
    goldenResidual (CF.pair hw k) = goldenResidual (CF.pair hw (h.index j+1)) := by
  have hj0 := h.index_mono (Nat.zero_le j)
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
      have hpos := ReadyPairs.den_pos hw (k+1)
      exact Nat.eq_of_mul_eq_mul_right hpos (hh.trans (one_mul _).symm)
    change goldenResidual ((CF.pair hw k).step hw) = _
    rw [goldenResidual_step hw _ hD,ih hk (by omega)]

theorem forward_golden_error {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) (j : ℕ) :
    let u := CF.pair hw (h.index j+1)
    |u.y/u.x-golden| ≤ 4*((h.Q j:ℝ)/h.U (j+1))^2 := by
  let u := CF.pair hw (h.index j+1)
  let v := CF.pair hw (h.index (j+1)-1)
  let Q : ℝ := h.Q j
  let U : ℝ := h.U (j+1)
  have hg : 0 < golden ∧ golden < 1 := reverseGolden_properties.1
  have hU : 0 < U := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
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

theorem sparse_ordinary_index {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    {j n : ℕ} (hl : h.index j+2 ≤ n) (hr : n < h.index (j+1)) :
    ∀ m, n ≠ h.index m ∧ n ≠ h.index m+1 := by
  intro m
  by_cases hm : m ≤ j
  · have H := h.index_mono hm
    omega
  · have H := h.index_mono (show j+1 ≤ m by omega)
    omega

theorem sparse_first_ordinary_rows {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (j : ℕ) (hQ : 4 ≤ h.Q j) :
    CF.den hw (h.index j+3)=h.Q j+h.P j ∧
      CF.den hw (h.index j+4)=2*h.Q j+h.P j := by
  have hj0 := h.index_mono (Nat.zero_le j)
  have hPQ : h.P j ≤ h.Q j := den_mono hw (Nat.le_succ _)
  have hsq : (h.Q j)^2 ≤ h.U (j+1) := by exact_mod_cast delayed_Q_squared h j
  have hU : 3*h.Q j < h.U (j+1) := by
    have H := Nat.mul_le_mul_right (h.Q j) hQ
    rw [← pow_two] at H
    omega
  have hn2 : h.index j+2 < h.index (j+1) := by
    by_contra! he
    have hden := den_mono hw he
    change h.U (j+1) ≤ h.Q j at hden
    omega
  have h₁ := h.ordinary (h.index j+2) (by omega) (sparse_ordinary_index h le_rfl hn2)
  rw [show h.index j+2-1=h.index j+1 by omega] at h₁
  change CF.den hw (h.index j+3)=h.Q j+h.P j at h₁
  have hn3 : h.index j+3 < h.index (j+1) := by
    by_contra! he
    have hden := den_mono hw he
    change h.U (j+1) ≤ CF.den hw (h.index j+3) at hden
    omega
  have h₂ := h.ordinary (h.index j+3) (by omega)
    (sparse_ordinary_index h (by omega) hn3)
  rw [show h.index j+3-1=h.index j+2 by omega] at h₂
  change CF.den hw (h.index j+4) = CF.den hw (h.index j+3)+h.Q j at h₂
  rw [h₁] at h₂
  exact ⟨h₁,by omega⟩

theorem sparse_cluster_small_errors {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) (j : ℕ) :
    let P : ℝ := h.P j
    let Q : ℝ := h.Q j
    let u := CF.pair hw (h.index j+1)
    (P/Q ≤ 2*P^(-0.01:ℝ)) ∧ (1/Q^2 ≤ 4*P^(-0.01:ℝ)) ∧
      |clusterTheta u-golden| ≤ 16*P^(-0.01:ℝ) := by
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let U : ℝ := h.U (j+1)
  let R := P^(-0.01:ℝ)
  let u := CF.pair hw (h.index j+1)
  have hP₁ : 1 ≤ P := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hP := zero_lt_one.trans_le hP₁
  have hQ₁ : 1 ≤ Q := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hQ := zero_lt_one.trans_le hQ₁
  have hQR : P^(1.72:ℝ)/2 ≤ Q := (h.Q_bounds j).1
  have hPU := delayed_Q_squared h j
  change Q^2 ≤ U at hPU
  have hU : 0 < U := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have h₁ : P/Q ≤ 2*R := by
    calc
      _ ≤ P/(P^(1.72:ℝ)/2) := div_le_div_of_nonneg_left hP.le (by positivity) hQR
      _ = 2*P^(-0.72:ℝ) := by
        rw [div_div_eq_mul_div,show P*2=2*P^(1:ℝ) by rw [Real.rpow_one]; ring,
          mul_div_assoc,← Real.rpow_sub hP]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hP₁ (by norm_num)) (by norm_num)
  have h₂ : Q/U ≤ 1/Q := by
    refine (div_le_div_of_nonneg_left hQ.le (sq_pos_of_pos hQ) hPU).trans_eq ?_
    field_simp [hQ.ne']
  have h₃ : 1/Q^2 ≤ 4*R := by
    calc
      _ ≤ 1/(P^(1.72:ℝ)/2)^2 := div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (by positivity) hQR 2)
      _ = 4*P^(-3.44:ℝ) := by
        rw [div_pow,div_div_eq_mul_div,one_mul,
          ← Real.rpow_natCast (P^(1.72:ℝ)) 2,← Real.rpow_mul hP.le,
          show (1.72:ℝ)*(2:ℕ)=3.44 by norm_num,Real.rpow_neg hP.le,div_eq_mul_inv]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hP₁ (by norm_num)) (by norm_num)
  have hθ := forward_golden_error h j
  change |clusterTheta u-golden| ≤ 4*(Q/U)^2 at hθ
  have hδ : |clusterTheta u-golden| ≤ 16*R := by
    have H := pow_le_pow_left₀ (div_nonneg hQ.le hU.le) h₂ 2
    have HH : (Q/U)^2 ≤ 1/Q^2 := H.trans_eq (by rw [div_pow,one_pow])
    linarith only [hθ,HH,h₃]
  exact ⟨h₁,h₃,hδ⟩

theorem Q_add_P_test {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) (j : ℕ) :
    let u := CF.pair hw (h.index j+1)
    let P : ℝ := h.P j
    let Q : ℝ := h.Q j
    Q^(2-r)*W*(1-8*(P/Q+|clusterTheta u-golden|/(1-golden))) ≤
      4*Real.pi^2*Strip.K ω r (h.Q j+h.P j) := by
  let u := CF.pair hw (h.index j+1)
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let T := clusterTheta u
  let δ := |T-golden|
  let s := P/Q+δ/(1-golden)
  let X := 1+s
  let q := h.Q j+h.P j
  have hP : 0 < P := u.qpos
  have hQ : 0 < Q := u.Qpos
  have hτ : 0 < 1-golden := by have := golden_bounds.2; linarith
  have hT : 0 < T ∧ T < 1 := clusterTheta_bounds u
  have hδ : 0 ≤ δ := abs_nonneg _
  have hs : 0 ≤ s := by unfold s; positivity
  have hX : 1 ≤ X := by unfold X; linarith
  have hX₀ := zero_lt_one.trans_le hX
  have hq : (q:ℝ)=Q+P := by simp [q,P,Q]
  have hq₀ : 0 < (q:ℝ) := by rw [hq]; positivity
  have hqN : 0 < q := Nat.cast_pos.mp hq₀
  have hc : 0 < chord ω q := chord_pos hw (by exact_mod_cast hqN.ne')
  have hqx : (q:ℝ) ≤ Q*X := by
    rw [hq]
    unfold X s
    have h₀ : 0 ≤ Q*(δ/(1-golden)) := by positivity
    have he : Q*(1+(P/Q+δ/(1-golden)))=Q+P+Q*(δ/(1-golden)) := by
      field_simp [hQ.ne',hτ.ne']; ring
    rw [he]
    linarith
  have hd : 1-T ≤ (1-golden)*X := by
    have hδ' := le_abs_self (golden-T)
    rw [abs_sub_comm] at hδ'
    change golden-T ≤ δ at hδ'
    unfold X s
    have he : (1-golden)*(1+(P/Q+δ/(1-golden)))=(1-golden)+(1-golden)*(P/Q)+δ := by
      field_simp [hQ.ne',hτ.ne']; ring
    rw [he]
    linarith [mul_nonneg hτ.le (div_nonneg hP.le hQ.le)]
  have he : err ω q ≤ u.x*(1-T) := by
    have hi : (q:ℤ)=(1:ℤ)*(u.Q:ℤ)+1*(u.q:ℤ) := by
      simp [q,u,ReadyPairs.P,ReadyPairs.Q,WidePairs.P,WidePairs.Q,CF.den_succ]; rfl
    have hn : u.P+u.p = (1:ℤ)*u.P+1*u.p := by simp
    have H := congrArg abs (cluster_signed_error u hi hn)
    rw [abs_mul,abs_mul,u.esign,one_mul,abs_of_pos u.xp] at H
    push_cast at H
    simp only [one_mul,abs_of_pos (sub_pos.mpr hT.2),T] at H
    exact (round_le ((q:ℝ)*ω) (u.P+u.p)).trans_eq (by simpa only [Int.cast_add] using H)
  have hx : u.x ≤ 1/Q := (le_div_iff₀ hQ).mpr (by
    change u.x*(u.Q:ℝ) ≤ 1
    rw [mul_comm]; exact u.x_upper.le)
  have hbound : chord ω q ≤ (2*Real.pi)*((1-golden)*X)/Q := by
    have hd' := mul_le_mul hx hd (sub_nonneg.mpr hT.2.le) (by positivity)
    calc
      _ ≤ (2*Real.pi)*err ω q := chord_upper ω _
      _ ≤ (2*Real.pi)*((1/Q)*((1-golden)*X)) :=
        mul_le_mul_of_nonneg_left (he.trans hd') (by positivity)
      _ = _ := by ring
  have hscale : Q^(2-r)*W*X^(-r-2) ≤ 4*Real.pi^2*Strip.K ω r q := by
    have hh := Real.rpow_le_rpow_of_nonpos hq₀ hqx (by norm_num [r] : -r ≤ 0)
    have hInv := inv_anti₀ (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le hbound 2)
    have hMain := mul_le_mul hh hInv (inv_nonneg.mpr (sq_nonneg _)) (by positivity :
      0 ≤ (q:ℝ)^(-r))
    unfold Strip.K
    rw [div_eq_mul_inv]
    have hM := mul_le_mul_of_nonneg_left hMain (show 0 ≤ 4*Real.pi^2 by positivity)
    apply (le_of_eq ?_).trans hM
    rw [Real.mul_rpow hQ.le hX₀.le,show -r-2 = -r + (-(2:ℝ)) by ring,
      Real.rpow_add hX₀,Real.rpow_neg hX₀.le (2:ℝ),Real.rpow_two,
      show 2-r = 2 + -r by ring,Real.rpow_add hQ,Real.rpow_two]
    unfold W w
    norm_num
    field_simp [hQ.ne',hX₀.ne',hτ.ne',Real.pi_ne_zero]
    ring
  have hrounded : 1-8*s ≤ X^(-r-2) := inverse_power_rounding hX le_rfl
  exact (mul_le_mul_of_nonneg_left hrounded (by unfold W w; positivity)).trans hscale

end KAM.III.ReadyPairs
