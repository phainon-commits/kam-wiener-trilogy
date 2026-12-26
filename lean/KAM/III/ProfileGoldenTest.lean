import KAM.III.ProfileMultipleTest
import KAM.III.ProfileClusterLabels

/-! The row Q+P and its sharp golden lower constant. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II

theorem Q_add_P_test {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j : ℕ) :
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
      simp [q,u,SparsePairs.P,SparsePairs.Q,CF.den_succ]
      rfl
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

end KAM.III.Profile
