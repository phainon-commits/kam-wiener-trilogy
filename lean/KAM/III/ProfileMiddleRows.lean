import KAM.III.ProfileUpperGolden

/-! The interval immediately below Q, viewed from the Q row. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II

theorem cluster_row_bound_from_chord {ω D B : ℝ} {i : ℕ}
    (hD : 0 < D) (hB : 0 < B) (hi : B ≤ (i:ℝ))
    (hChord : 1/D ≤ chord ω i) :
    4*Real.pi^2*Strip.K ω r i ≤ 64*D^2*B^(-r) := by
  have hInv := inv_anti₀ (sq_pos_of_pos (div_pos zero_lt_one hD))
    (pow_le_pow_left₀ (by positivity) hChord 2)
  rw [one_div,inv_pow,inv_inv] at hInv
  have hPow := Real.rpow_le_rpow_of_nonpos hB hi (by norm_num [r] : -r≤0)
  have H := mul_le_mul hPow hInv (inv_nonneg.mpr (sq_nonneg _)) (by positivity :
    0 ≤ B^(-r))
  have hPi : 4*Real.pi^2 ≤ 64 := by nlinarith [Real.pi_pos,Real.pi_lt_four]
  unfold Strip.K
  rw [div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans
    ((mul_le_mul_of_nonneg_right hPi (by positivity)).trans_eq (by ring))

theorem middle_cluster_rows {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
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

end KAM.III.Profile
