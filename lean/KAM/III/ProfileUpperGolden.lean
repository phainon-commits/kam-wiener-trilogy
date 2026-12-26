import KAM.III.ProfileLowRows

/-! The two short ordinary intervals above the jump at Q. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II

theorem upper_golden_bracket {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (j q : ℕ) (hQ : 10 ≤ h.Q j) (hq : h.Q j ≤ q)
    (hq' : q < 2*h.Q j+h.P j)
    {e : ℝ} (he₀ : 0 ≤ e) (he : e ≤ 1/16)
    (hfrac : (h.P j:ℝ)/(h.Q j:ℝ) ≤ e)
    (hθ : |clusterTheta (CF.pair hw (h.index j+1))-golden| ≤ (1-golden)*e)
    (hsmall : 3/(h.Q j:ℝ)^2 ≤ e) :
    4*Real.pi^2*Strip.K ω r q ≤ W*(h.Q j:ℝ)^(2-r)*(1+12*e) := by
  let u := CF.pair hw (h.index j+1)
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let θ := clusterTheta u
  let d := 1-golden
  have hP : 0 < P := u.qpos
  have hQ₀ : 0 < Q := u.Qpos
  have hq₀ : 0 < (q:ℝ) := hQ₀.trans_le (Nat.cast_le.mpr hq)
  have hQ' : 10 ≤ Q := Nat.cast_le.mpr hQ
  have hd : 0 < d := by unfold d; linarith [golden_bounds.2]
  have hD₀ : d ≤ golden := by unfold d; linarith [golden_bounds.1]
  have hΘ := clusterTheta_bounds u
  have hs := abs_le.mp hθ
  change -(d*e) ≤ θ-golden ∧ θ-golden ≤ d*e at hs
  have hβ (β : ℝ) (hβ : β=θ ∨ β=1-θ) : d*(1-e) ≤ β ∧ β ≤ 1 := by
    rcases hβ with rfl|rfl
    · exact ⟨by unfold d at hs hD₀ ⊢; nlinarith only [hs.1,hD₀], hΘ.2.le⟩
    · exact ⟨by unfold d at hs ⊢; nlinarith only [hs.2],by linarith [hΘ.1]⟩
  have hX : 0 ≤ 1-e := by linarith
  have hxlo : (1-e)/Q ≤ u.x := by
    have hD : (u.Q:ℝ)+clusterTheta u*(u.q:ℝ) ≤ Q*(1+e) := by
      change Q+θ*P ≤ Q*(1+e)
      have h := (div_le_iff₀ hQ₀).mp hfrac
      change P ≤ e*Q at h
      linarith only [h,mul_le_of_le_one_left hP.le hΘ.2.le]
    rw [pair_error_scale u]
    have h₁ : (1-e) ≤ 1/(1+e) := (le_div_iff₀ (by positivity)).mpr
      (by nlinarith only [sq_nonneg e])
    have hDpos : 0 < (u.Q:ℝ)+clusterTheta u*(u.q:ℝ) :=
      add_pos_of_pos_of_nonneg u.Qpos (mul_nonneg hΘ.1.le u.qpos.le)
    calc
      _ ≤ (1/(1+e))/Q := div_le_div_of_nonneg_right h₁ hQ₀.le
      _ = 1/(Q*(1+e)) := by rw [div_div,mul_comm (1+e) Q]
      _ ≤ _ := div_le_div_of_nonneg_left zero_le_one hDpos hD
  have hxhi : u.x ≤ 1/Q := (le_div_iff₀ hQ₀).mpr (by
    change u.x*(u.Q:ℝ) ≤ 1
    rw [mul_comm]; exact u.x_upper.le)
  have hRef (β : ℝ) (hβ' : β=θ ∨ β=1-θ) {v : ℕ}
      (hError : err ω v = u.x*β) :
      ((2*Real.pi*d)/Q)*(1-3*e) ≤ chord ω v := by
    have hh := hβ β hβ'
    have hβ₀ := (mul_nonneg hd.le hX).trans hh.1
    have hElo : (d/Q)*(1-e)^2 ≤ err ω v := by
      rw [hError,show (d/Q)*(1-e)^2=((1-e)/Q)*(d*(1-e)) by ring]
      exact mul_le_mul hxlo hh.1 (mul_nonneg hd.le hX) u.xp.le
    have hEhi : err ω v ≤ 1/Q := by rw [hError]; exact
      (mul_le_of_le_one_right u.xp.le hh.2).trans hxhi
    have hS : 1-e ≤ 1-3*(err ω v)^2 := by
      have H := pow_le_pow_left₀ (err_nonneg ω v) hEhi 2
      rw [div_pow,one_pow] at H
      have hsmall' := hsmall
      change 3/Q^2 ≤ e at hsmall'
      have HH : 3*(err ω v)^2 ≤ 3/Q^2 := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤3)
      linarith only [HH,hsmall']
    refine le_trans ?_ (chord_sine_lower ω v)
    have hh' := mul_le_mul_of_nonneg_left (mul_le_mul hElo hS hX (err_nonneg ω v))
      (by positivity : 0 ≤ 2*Real.pi)
    have hc : 1-3*e ≤ (1-e)^3 := by
      have H := mul_nonneg (sq_nonneg e) (show 0 ≤ 3-e by linarith)
      nlinarith only [H]
    exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*Real.pi*d/Q)).trans (by
      convert hh' using 1 <;> ring)
  obtain ⟨h₁,h₂⟩ := sparse_first_ordinary_rows h j (by omega)
  let q₁ := h.Q j+h.P j
  have eqQ : (CF.pair hw (h.index j+2)).q = h.Q j := rfl
  have eqQ₁ : (CF.pair hw (h.index j+2)).Q = q₁ := h₁
  have eqQ₂ : (CF.pair hw (h.index j+3)).Q = 2*h.Q j+h.P j := h₂
  have q₁pos : 0 < q₁ := by omega
  have hc : (2*Real.pi*d/Q)*(1-3*e) ≤ chord ω q := by
    by_cases hmid : q < q₁
    · let v := CF.pair hw (h.index j+2)
      have hv : v.q < v.Q := by change (CF.pair hw (h.index j+2)).q < _; rw [eqQ,eqQ₁]; omega
      have he₁ : err ω (h.Q j) = u.x*θ := by
        rw [← eqQ,v.err_eq hv]
        change u.y = u.x*(u.y/u.x)
        field_simp [u.xp.ne']
      exact (hRef θ (.inl rfl) he₁).trans
        (v.chord_best hv (by omega) (by change q < (CF.pair hw (h.index j+2)).Q; rwa [eqQ₁]))
    · let v := CF.pair hw (h.index j+3)
      have hvq : v.q = q₁ := h₁
      have hv : v.q < v.Q := by change v.q < (CF.pair hw (h.index j+3)).Q; rw [hvq,eqQ₂]; omega
      have he₂ : err ω q₁ = u.x*(1-θ) := by
        have hi : (q₁:ℤ)=(1:ℤ)*(u.Q:ℤ)+1*(u.q:ℤ) := by
          simp only [q₁,Nat.cast_add,one_mul]
          rfl
        have hs₁ : |(1:ℝ)-clusterTheta u|=1-θ := abs_of_pos (sub_pos.mpr hΘ.2)
        have hsm : u.x*(1-θ)<1/2 :=
          ((mul_le_of_le_one_right u.xp.le (by linarith [hΘ.1])).trans hxhi).trans_lt
            ((div_lt_iff₀ hQ₀).2 (by linarith))
        have hn := cluster_label_of_small_error u hi (by simpa only [Int.cast_one,one_mul,hs₁] using hsm)
        have H := congrArg abs (cluster_signed_error u hi hn)
        rw [abs_mul,abs_mul,u.esign,one_mul,abs_of_pos u.xp] at H
        simpa only [Int.cast_one,one_mul,hs₁,err,residue] using H
      have hb := v.chord_best hv (k:=q) (by omega)
        (by change q < (CF.pair hw (h.index j+3)).Q; rwa [eqQ₂])
      rw [hvq] at hb
      exact (hRef (1-θ) (.inr rfl) he₂).trans hb
  have hp : 0 < 1-3*e := by linarith
  have hcc : 0 < (2*Real.pi*d/Q)*(1-3*e) := by positivity
  have hInv := inv_anti₀ (sq_pos_of_pos hcc) (pow_le_pow_left₀ hcc.le hc 2)
  have hPow : (q:ℝ)^(-r) ≤ Q^(-r) :=
    Real.rpow_le_rpow_of_nonpos hQ₀ (Nat.cast_le.mpr hq) (by norm_num [r])
  have hArg : ((1-3*e)^2)⁻¹ ≤ 1+12*e := by
    apply (inv_le_iff_one_le_mul₀ (sq_pos_of_pos hp)).mpr
    have h₁ : 1-6*e ≤ (1-3*e)^2 := by nlinarith [sq_nonneg e]
    have h₂ : 1 ≤ (1+12*e)*(1-6*e) := by
      nlinarith only [mul_nonneg he₀ (show 0 ≤ 6-72*e by linarith)]
    exact h₂.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  unfold Strip.K
  rw [div_eq_mul_inv]
  calc
    _ ≤ 4*Real.pi^2*(Q^(-r)*(((2*Real.pi*d/Q)*(1-3*e))^2)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hPow hInv (inv_nonneg.mpr (sq_nonneg _)) (by positivity)) (by positivity)
    _ = W*Q^(2-r)*((1-3*e)^2)⁻¹ := by
      rw [show 2-r=2 + -r by ring,Real.rpow_add hQ₀,Real.rpow_two]
      unfold W w d
      norm_num
      field_simp [Real.pi_ne_zero,hQ₀.ne',hd.ne',hp.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hArg (by unfold W w; positivity)

end KAM.III.Profile
