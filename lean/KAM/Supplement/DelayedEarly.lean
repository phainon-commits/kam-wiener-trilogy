import KAM.Supplement.DelayedConvergents
import KAM.III.ProfileLinearUpper

/-! The cutoff, middle, and first two golden intervals for bounded-delay pairs. -/
noncomputable section
namespace KAM.III.ReadyPairs
open KAM.I KAM.I.Strip KAM.II KAM.III.Profile

theorem upper_golden_bracket {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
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

theorem middle_cluster_rows {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (j i : ℕ) (hP : 4 ≤ (h.P j:ℝ)) (hRatio : 1024*(h.P j:ℝ) ≤ (h.Q j:ℝ))
    (hθ : 1/2 ≤ clusterTheta (CF.pair hw (h.index j+1)))
    (hi : (h.Q j:ℝ)/2 ≤ (i:ℝ)) (hQi : i < h.Q j) :
    4*Real.pi^2*Strip.K ω r i ≤ W*(h.Q j:ℝ)^(2-r) := by
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let I : ℝ := i
  let a : ℤ := (h.Q j:ℤ)-i
  let u := CF.pair hw (h.index j+1)
  let θ := clusterTheta u
  have hP₀ : 0 < P := u.qpos
  have hQ₀ : 0 < Q := u.Qpos
  have hΘ := clusterTheta_bounds u
  have ha : (a:ℝ)=Q-I := by unfold a Q I; push_cast; rfl
  have ha₀ : 0 < (a:ℝ) := by
    rw [ha]
    exact sub_pos.mpr (Nat.cast_lt.mpr hQi)
  have haQ : |(a:ℝ)| ≤ Q/2 := by
    rw [abs_of_pos ha₀,ha]
    change Q/2 ≤ I at hi
    linarith
  have hE : err ω (h.Q j:ℤ) ≤ 1/Q := by
    have H := History.PairError_right u
    exact (round_le ((u.Q:ℝ)*ω) u.P).trans H.le
  have hXlo : 1/(P+Q) ≤ u.x := (div_le_iff₀ (add_pos hP₀ hQ₀)).mpr
    (by rw [mul_comm]; exact u.x_lower.le)
  have hXhi : u.x ≤ 1/Q := (le_div_iff₀ hQ₀).mpr
    (by rw [mul_comm]; exact u.x_upper.le)
  have hPq : P ≤ Q := by change 1024*P ≤ Q at hRatio; linarith
  have hWeak : 1/(5*P) ≤ chord ω i → 4*Real.pi^2*Strip.K ω r i ≤ W*Q^(2-r) := by
    intro hC
    have H := cluster_row_bound_from_chord (by positivity : 0 < 5*P)
      (by positivity : 0 < Q/2) hi hC
    have hE : (Q/2)^(-r) ≤ 64*Q^(-r) := by
      rw [Real.div_rpow hQ₀.le (by norm_num : (0:ℝ)≤2),div_eq_mul_inv,mul_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
        (by norm_num [r] : -(-r) ≤ 6)).trans_eq (by rw [Real.rpow_ofNat]; norm_num)
    have hRat : P ≤ Q/1024 := by linarith only [hRatio]
    calc
      _ ≤ 64*(5*P)^2*(Q/2)^(-r) := H
      _ ≤ 64*(5*P)^2*(64*Q^(-r)) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ 64*(5*(Q/1024))^2*(64*Q^(-r)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hRat (by norm_num)) 2)
          (by norm_num)) (by positivity)
      _ = (25/256:ℝ)*Q^(2-r) := by
        rw [show 2-r=2 + -r by ring,Real.rpow_add hQ₀,Real.rpow_two]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((by norm_num : (25/256:ℝ)≤6.85).trans peak_lower)
        (by positivity)
  by_cases hm : (u.q:ℤ) ∣ a
  · obtain ⟨m,hm⟩ := hm
    have hmR : (a:ℝ)=P*(m:ℝ) := by rw [hm,Int.cast_mul,Int.cast_natCast]; rfl
    have hmpos : 0 < (m:ℝ) := by
      have H := ha₀
      rw [hmR] at H
      exact pos_of_mul_pos_right H hP₀.le
    have hmone : 1 ≤ (m:ℝ) := by
      have H : 0 < m := by exact_mod_cast hmpos
      exact_mod_cast H
    have hmU : (m:ℝ) ≤ Q/(2*P) := by
      rw [abs_of_pos ha₀,hmR] at haQ
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [haQ]
    have hiL : (i:ℤ)=(1:ℤ)*(u.Q:ℤ)+(-m)*(u.q:ℤ) := by
      have H : (h.Q j:ℤ)-i=(h.P j:ℤ)*m := hm
      change (i:ℤ)=1*(h.Q j:ℤ)+(-m)*(h.P j:ℤ)
      linear_combination -H
    have hAbs : |(↑(-m):ℝ)-((1:ℤ):ℝ)*clusterTheta u| = (m:ℝ)+θ := by
      rw [Int.cast_neg,Int.cast_one,one_mul,abs_of_neg (by linarith [hΘ.1])]
      ring
    have hnear : u.x*|(↑(-m):ℝ)-((1:ℤ):ℝ)*clusterTheta u| < 1/2 := by
      rw [hAbs]
      refine (mul_le_mul hXhi (add_le_add hmU hΘ.2.le) (by positivity) (by positivity)).trans_lt ?_
      have hP' : 4 ≤ P := hP
      have hQ' : 4 ≤ Q := hP'.trans hPq
      have hmP : 1/(2*P) ≤ 1/8 := (div_le_iff₀ (by positivity)).2 (by linarith)
      have hmQ : 1/Q ≤ 1/4 := (div_le_iff₀ hQ₀).2 (by linarith)
      have he : (1/Q)*(Q/(2*P)+1)=1/(2*P)+1/Q := by field_simp [hP₀.ne',hQ₀.ne']
      rw [he]
      linarith
    have hN := cluster_label_of_small_error u hiL hnear
    have H := congrArg abs (cluster_signed_error u hiL hN)
    rw [abs_mul,abs_mul,u.esign,one_mul,abs_of_pos u.xp,hAbs] at H
    have hErr : err ω i = u.x*((m:ℝ)+θ) := H
    have hBest := chord_lower ω (i:ℤ)
    rw [hErr] at hBest
    by_cases hI : (0.9:ℝ)*Q ≤ I
    · have hx : (5/6:ℝ)/Q ≤ u.x := by
        apply ((div_le_div_iff₀ hQ₀ (add_pos hP₀ hQ₀)).2 ?_).trans hXlo
        have H : 1024*P ≤ Q := hRatio
        linarith
      have hC : 1/(Q/5) ≤ chord ω i := by
        have hLo := mul_le_mul hx (show (1.5:ℝ) ≤ (m:ℝ)+θ by linarith)
          (by norm_num) u.xp.le
        have hh : 1/(Q/5)=4*((5/6:ℝ)/Q*1.5) := by ring
        rw [hh]
        exact (mul_le_mul_of_nonneg_left hLo (by norm_num)).trans hBest
      have HR := cluster_row_bound_from_chord (by positivity : 0 < Q/5)
        (by positivity : 0 < 0.9*Q) hI hC
      have hCP : (0.9:ℝ)^(-r) ≤ (10/9:ℝ)^6 := by
        rw [Real.rpow_neg (by norm_num : (0:ℝ)≤0.9),← Real.inv_rpow (by norm_num),
          show (0.9:ℝ)⁻¹=10/9 by norm_num,← Real.rpow_natCast (10/9:ℝ) 6]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [r])
      calc
        _ ≤ 64*(Q/5)^2*((0.9*Q)^(-r)) := HR
        _ ≤ 64*(Q/5)^2*((10/9:ℝ)^6*Q^(-r)) := by
          rw [Real.mul_rpow (by norm_num : (0:ℝ)≤0.9) hQ₀.le]
          gcongr
        _ = (64/25*(10/9:ℝ)^6)*Q^(2-r) := by
          rw [show 2-r=2 + -r by ring,Real.rpow_add hQ₀,Real.rpow_two]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((by norm_num : (64/25*(10/9:ℝ)^6)≤6.85).trans peak_lower) (by positivity)
    · apply hWeak
      have hM : Q/(10*P) ≤ (m:ℝ) := by
        apply (div_le_iff₀ (by positivity)).mpr
        linarith only [ha,hmR,lt_of_not_ge hI]
      have hx : 1/(2*Q) ≤ u.x :=
        (div_le_div_of_nonneg_left zero_le_one (add_pos hP₀ hQ₀) (by linarith)).trans hXlo
      have hb := mul_le_mul hx (hM.trans (le_add_of_nonneg_right hΘ.1.le)) (by positivity) u.xp.le
      have he : 1/(5*P)=4*(1/(2*Q)*(Q/(10*P))) := by
        field_simp [hP₀.ne',hQ₀.ne']
        norm_num
      rw [he]
      exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans hBest
  · apply hWeak
    have H := History.off_lattice_divisor u hm haQ
    have hChord : 1/P ≤ chord ω a := (div_le_iff₀ hP₀).2 (by
      change 1 ≤ chord ω a*(u.q:ℝ)
      rw [mul_comm]
      exact H)
    have hDist : err ω a ≤ err ω (h.Q j:ℤ)+err ω i :=
      (err_sub ω (h.Q j:ℤ) (i:ℤ)).trans (abs_sub _ _)
    have hU := (chord_upper ω a).trans (mul_le_mul_of_nonneg_left (hDist.trans
      (add_le_add_left hE _)) (by positivity : 0 ≤ 2*Real.pi))
    have hB := chord_lower ω (i:ℤ)
    have hQR : 1/Q ≤ 1/(1024*P) := div_le_div_of_nonneg_left zero_le_one (by positivity) hRatio
    have hD := mul_le_mul_of_nonneg_left hQR (by norm_num : (0:ℝ)≤8)
    have hErr := (mul_le_mul_of_nonneg_right (show 2*Real.pi ≤ 8 by linarith [Real.pi_lt_four])
      (add_nonneg (by positivity : 0 ≤ 1/Q) (err_nonneg ω i)))
    have hA : 8*(1/(1024*P))=1/P/128 := by ring
    rw [hA] at hD
    rw [show 1/(5*P)=(1/P)/5 by ring]
    linarith only [hChord,hU,hErr,hD,hB,(by positivity : 0 ≤ 1/P)]

theorem linear_early_cluster_upper {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (j N i : ℕ) (hP : 4 ≤ (h.P j:ℝ)) (hPQ : 1024*(h.P j:ℝ) ≤ (h.Q j:ℝ))
    (hRsmall : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (hi : N < i) (hlate : i < 2*h.Q j+h.P j) :
    4*Real.pi^2*Strip.K ω r i ≤ clusterLambda (h.P j) (h.Q j) N W*
      (1+8192*clusterLinearError (h.P j) N) := by
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let k : ℝ := (N:ℝ)+1
  let I : ℝ := i
  let R := P^(-0.01:ℝ)
  let u := CF.pair hw (h.index j+1)
  let Λ := clusterLambda P Q N W
  have hP₀ : 0 < P := u.qpos
  have hQ₀ : 0 < Q := u.Qpos
  have hP₁ : 1 ≤ P := by linarith [hP]
  have hk : 0 < k := by unfold k; positivity
  have hki : k ≤ I := by dsimp [k,I]; exact_mod_cast hi
  have hR : 0 ≤ R := by unfold R; positivity
  change R ≤ 1/1024 at hRsmall
  have hQ₁₀ : 10 ≤ h.Q j := by
    have H : (10:ℝ) ≤ (h.Q j:ℝ) := by linarith [hP,hPQ]
    exact_mod_cast H
  obtain ⟨ha,hb,hc⟩ := sparse_cluster_small_errors h j
  change P/Q ≤ 2*R at ha
  change 1/Q^2 ≤ 4*R at hb
  change |clusterTheta u-golden| ≤ 16*R at hc
  have hΛ : 0 < Λ := clusterLambda_pos hP₀ hQ₀ _ _
  have hG : gain r P Q k ≤ Λ := le_max_left _ _
  have hW : W*Q^(2-r) ≤ Λ := le_max_right _ _
  have hWb : Q^(2-r) ≤ W*Q^(2-r) := le_mul_of_one_le_left (by positivity)
    ((by norm_num : (1:ℝ)≤6.85).trans peak_lower)
  have hE : 0 ≤ clusterLinearError P N := by unfold clusterLinearError; positivity
  have hR' : R ≤ clusterLinearError P N := le_add_of_nonneg_right (by positivity)
  have lift (b : ℝ) (hb : b ≤ 8192*clusterLinearError P N) (hb' : 0 ≤ 1+b)
      (a : ℝ) (ha : a ≤ Λ) (hmain : 4*Real.pi^2*Strip.K ω r i ≤ a*(1+b)) :
      4*Real.pi^2*Strip.K ω r i ≤ Λ*(1+8192*clusterLinearError P N) :=
    hmain.trans ((mul_le_mul_of_nonneg_right ha hb').trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hb 1) hΛ.le))
  change _ ≤ Λ*(1+8192*clusterLinearError P N)
  by_cases hIQ : h.Q j ≤ i
  · have he : 64*R ≤ 1/16 := by linarith [hRsmall]
    have hD : (0.3:ℝ) ≤ 1-golden := by linarith [golden_bounds.2]
    have hc' : |clusterTheta u-golden| ≤ (1-golden)*(64*R) := hc.trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hD (show 0 ≤ 64*R by positivity),hR])
    have hb' : 3/Q^2 ≤ 64*R := by rw [← mul_one_div]; linarith only [hb,hR]
    have hr : 12*(64*R) ≤ 8192*clusterLinearError P N := by linarith only [hR',hR]
    exact lift _ hr (by positivity) _ hW
      (upper_golden_bracket h j i hQ₁₀ hIQ hlate (by positivity) he
        (by linarith only [ha,hR]) hc' hb')
  · by_cases hhalf : Q/2 ≤ I
    · have hθ : 1/2 ≤ clusterTheta u := by
        have H := (abs_le.mp hc).1
        have hs : R ≤ 1/1024 := hRsmall
        linarith only [H,hs,golden_bounds.1]
      exact lift 0 (by positivity) (by norm_num) _ hW
        (by simpa only [add_zero,mul_one] using
          middle_cluster_rows h j i hP hPQ hθ hhalf (lt_of_not_ge hIQ))
    · have hiQ : I ≤ Q/2 := le_of_not_ge hhalf
      by_cases hline : (u.q:ℤ) ∣ (i:ℤ)
      · obtain ⟨n,hnEq⟩ := Int.natCast_dvd_natCast.mp hline
        have hn : 0 < n := by
          by_contra! h
          rw [Nat.eq_zero_of_le_zero h,mul_zero] at hnEq
          omega
        have HH := low_aligned_row hw u ((by norm_num : (2:ℝ)≤4).trans hP) (hnEq.trans (Nat.mul_comm _ _)) hn hiQ
        change _ ≤ gain r P Q I*((1+P/Q)/(1-3/P^2))^2 at HH
        have hMono : gain r P Q I ≤ gain r P Q k :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hk hki (by norm_num [r])) (by positivity)
        have hSmall : 3/P^2 ≤ 3*R := by
          rw [← mul_one_div,one_div,← Real.rpow_two,← Real.rpow_neg hP₀.le]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP₁ (by norm_num)) (by norm_num)
        have hb₀ : 0 < 1-3/P^2 := by
          have hs : R ≤ 1/1024 := hRsmall
          linarith only [hSmall,hs]
        have hfrac : (1+P/Q)/(1-3/P^2) ≤ 1+10*R := by
          apply (div_le_iff₀ hb₀).2
          have hB1 : 1+10*R ≤ 2 := by linarith [hRsmall]
          have H := mul_le_mul hB1 hSmall (show 0 ≤ 3/P^2 by positivity)
            (by norm_num : 0 ≤ (2:ℝ))
          nlinarith only [ha,H,hR]
        have hs : R ≤ 1/1024 := hRsmall
        have Hsq : ((1+P/Q)/(1-3/P^2))^2 ≤ 1+21*R :=
          (pow_le_pow_left₀ (by positivity) hfrac 2).trans
            (by nlinarith only [mul_le_mul_of_nonneg_right hs hR,hR])
        have hmain := HH.trans (mul_le_mul (hMono.trans hG) Hsq (sq_nonneg _) hΛ.le)
        exact lift _ (by linarith only [hR,hR']) (by positivity) _ le_rfl hmain
      · have H := low_nonaligned_row u hk hki hiQ hline
        change _ ≤ min (64*(k/Q)^2*gain r P Q k) (64*P^2*I^(-r)) at H
        by_cases hshort : k ≤ Q*P^(-0.02:ℝ)
        · have hx : (k/Q)^2 ≤ R := by
            have H := (div_le_iff₀ hQ₀).2 (by simpa only [mul_comm Q] using hshort)
            refine (pow_le_pow_left₀ (by positivity) H 2).trans ?_
            rw [← Real.rpow_natCast (P^(-0.02:ℝ)) 2,← Real.rpow_mul hP₀.le]
            exact Real.rpow_le_rpow_of_exponent_le hP₁ (by norm_num)
          have HH := H.trans (min_le_left _ _)
          have hxx : 64*(k/Q)^2*gain r P Q k ≤ 64*R*gain r P Q k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num))
              (show 0 ≤ gain r P Q k by unfold gain; positivity)
          have hgg := mul_le_mul_of_nonneg_left hG (show 0 ≤ 64*R by positivity)
          refine (HH.trans (hxx.trans hgg)).trans ?_
          have h₁ : 64*R ≤ 1+8192*clusterLinearError P N := by linarith only [hR,hR']
          exact (mul_le_mul_of_nonneg_right h₁ hΛ.le).trans_eq (mul_comm _ _)
        · have hs : Q*P^(-0.02:ℝ) ≤ I := (le_of_not_ge hshort).trans hki
          have Hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < Q*P^(-0.02:ℝ)) hs
            (by norm_num [r] : -r ≤ 0)
          rw [Real.mul_rpow hQ₀.le (by positivity),← Real.rpow_mul hP₀.le] at Hpow
          have HP : P^2*P^((-0.02:ℝ)*(-r)) ≤ 4*Q^2*R := by
            have Hq := (h.Q_bounds j).1
            change P^(1.72:ℝ)/2 ≤ Q at Hq
            have Hq' : P^(3.44:ℝ) ≤ 4*Q^2 := by
              have H := pow_le_pow_left₀ (by positivity) (show P^(1.72:ℝ) ≤ 2*Q by linarith) 2
              rw [← Real.rpow_natCast (P^(1.72:ℝ)) 2,← Real.rpow_mul hP₀.le] at H
              norm_num at H
              nlinarith only [H]
            have Hexp : P^2*P^((-0.02:ℝ)*(-r)) ≤ P^(3.44:ℝ)*R := by
              unfold R
              rw [← Real.rpow_two,← Real.rpow_add hP₀,← Real.rpow_add hP₀]
              exact Real.rpow_le_rpow_of_exponent_le hP₁ (by norm_num [r])
            exact Hexp.trans (mul_le_mul_of_nonneg_right Hq' hR)
          have HH := H.trans (min_le_right _ _)
          have hFinal : 64*P^2*I^(-r) ≤ 256*R*Q^(2-r) := by
            have hmul := mul_le_mul_of_nonneg_left Hpow (show 0 ≤ 64*P^2 by positivity)
            have hMul := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right HP (show 0 ≤ Q^(-r) by positivity)) (by norm_num : (0:ℝ)≤64)
            rw [show 2-r=2 + -r by ring,Real.rpow_add hQ₀,Real.rpow_two]
            nlinarith only [hmul,hMul]
          refine (HH.trans (hFinal.trans (mul_le_mul_of_nonneg_left (hWb.trans hW) (by positivity)))).trans ?_
          have h₁ : 256*R ≤ 1+8192*clusterLinearError P N := by linarith only [hR,hR']
          exact (mul_le_mul_of_nonneg_right h₁ hΛ.le).trans_eq (mul_comm _ _)

end KAM.III.ReadyPairs
