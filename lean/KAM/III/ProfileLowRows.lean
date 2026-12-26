import KAM.III.ProfileLateRows
import KAM.III.PairQuietDivisor
import Mathlib.Analysis.Real.Pi.Bounds

/-! The two kinds of low row before the Q cluster. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II

theorem chord_sine_lower (ω : ℝ) (i : ℤ) :
    (2*Real.pi*err ω i)*(1-3*(err ω i)^2) ≤ chord ω i := by
  have h := Real.sin_ge_sub_cube (mul_nonneg Real.pi_pos.le (err_nonneg ω i))
  rw [chord_eq]
  have hp : Real.pi^2 ≤ 18 := (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2).trans (by norm_num)
  have he := mul_nonneg (sub_nonneg.mpr hp) (pow_nonneg (err_nonneg ω i) 3)
  have hπ := mul_nonneg Real.pi_pos.le he
  nlinarith only [h,hπ]

theorem low_nonaligned_row {ω : ℝ} (u : CF.Pair ω) {k : ℝ} {i : ℕ}
    (hk : 0 < k) (hi : k ≤ (i:ℝ)) (hiQ : (i:ℝ) ≤ (u.Q:ℝ)/2)
    (hres : ¬(u.q:ℤ) ∣ (i:ℤ)) :
    4*Real.pi^2*Strip.K ω r i ≤
      min (64*(k/(u.Q:ℝ))^2*gain r (u.q:ℝ) (u.Q:ℝ) k)
        (64*(u.q:ℝ)^2*(i:ℝ)^(-r)) := by
  have h := History.off_lattice_divisor u hres (by
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]; exact hiQ)
  have hs : ((u.q:ℝ)⁻¹) ≤ chord ω i := (inv_le_iff_one_le_mul₀ u.qpos).mpr
    (by simpa only [mul_comm] using h)
  have hInv := inv_anti₀ (sq_pos_of_pos (inv_pos.mpr u.qpos))
    (pow_le_pow_left₀ (inv_nonneg.mpr u.qpos.le) hs 2)
  rw [inv_pow,inv_inv] at hInv
  have hπ : 4*Real.pi^2 ≤ 64 := by nlinarith [Real.pi_pos,Real.pi_lt_four]
  have H : 4*Real.pi^2*Strip.K ω r i ≤ 64*(u.q:ℝ)^2*(i:ℝ)^(-r) := by
    unfold Strip.K
    rw [div_eq_mul_inv]
    calc
      _ ≤ (4*Real.pi^2)*((i:ℝ)^(-r)*(u.q:ℝ)^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hInv (by positivity)) (by positivity)
      _ ≤ 64*((i:ℝ)^(-r)*(u.q:ℝ)^2) := mul_le_mul_of_nonneg_right hπ (by positivity)
      _ = _ := by ring
  refine le_min (H.trans ?_) H
  have he := Real.rpow_le_rpow_of_nonpos hk hi (by norm_num [r] : -r≤0)
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  unfold gain
  rw [show -r-2 = -r + (-2:ℝ) by ring,Real.rpow_add hk,Real.rpow_neg hk.le (2:ℝ),Real.rpow_two]
  field_simp [hk.ne',u.Qpos.ne']

theorem low_aligned_row {ω : ℝ} (_hw : Irrational ω) (u : CF.Pair ω) {i n : ℕ}
    (hP : 2 ≤ (u.q:ℝ)) (hi : i=n*u.q) (hn : 0 < n)
    (hiQ : (i:ℝ) ≤ (u.Q:ℝ)/2) :
    4*Real.pi^2*Strip.K ω r i ≤
      gain r (u.q:ℝ) (u.Q:ℝ) (i:ℝ) *
        (((1+(u.q:ℝ)/u.Q)/(1-3/(u.q:ℝ)^2))^2) := by
  let P : ℝ := u.q
  let Q : ℝ := u.Q
  let I : ℝ := i
  have hP₀ : 0 < P := u.qpos
  have hQ₀ : 0 < Q := u.Qpos
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hiR : I=(n:ℝ)*P := by simp [I,P,hi]
  have hI : 0 < I := by rw [hiR]; positivity
  have hnQ : (n:ℝ) ≤ Q/2 := by
    have H : (n:ℝ)*P ≤ Q/2 := hiR ▸ hiQ
    exact (le_mul_of_one_le_right hn₀.le (by linarith)).trans H
  have hLat : err ω i = (n:ℝ)*u.x := by
    rw [hi,Nat.cast_mul]
    simpa only [Int.cast_natCast,abs_of_nonneg hn₀.le] using
      History.lattice_error u (n:=(n:ℤ))
        (by simpa only [Int.cast_natCast,abs_of_nonneg hn₀.le] using hnQ)
  have hXL : 1/(P+Q) ≤ u.x := (div_le_iff₀ (add_pos hP₀ hQ₀)).mpr
    (by rw [mul_comm]; exact u.x_lower.le)
  have hXU : u.x ≤ 1/Q := (le_div_iff₀ hQ₀).mpr
    (by rw [mul_comm]; exact u.x_upper.le)
  have hErr : err ω i ≤ 1/P := by
    rw [hLat]
    refine (mul_le_mul_of_nonneg_left hXU hn₀.le).trans ?_
    rw [mul_one_div]
    apply (div_le_div_iff₀ hQ₀ hP₀).mpr
    have H : I ≤ Q/2 := hiQ
    rw [← hiR,one_mul]
    linarith
  have hDen : 0 < 1-3/P^2 := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ (sq_pos_of_pos hP₀)).mpr (by nlinarith only [sq_nonneg (P-2),hP])
  have hRel : 1-3/P^2 ≤ 1-3*(err ω i)^2 := by
    have hh := pow_le_pow_left₀ (err_nonneg ω i) hErr 2
    rw [div_pow,one_pow] at hh
    rw [div_eq_mul_inv]
    have he : (P^2)⁻¹=1/P^2 := (one_div _).symm
    rw [he]
    linarith only [hh]
  let A := (2*Real.pi)*(I/(P*Q))*((1-3/P^2)/(1+P/Q))
  have hA : 0 < A := by unfold A; positivity
  have hC : A ≤ chord ω i := by
    refine le_trans ?_ (chord_sine_lower ω i)
    unfold A
    have hL : I/(P*Q)/(1+P/Q) ≤ err ω i := by
      rw [hLat,hiR]
      have H := mul_le_mul_of_nonneg_left hXL hn₀.le
      refine (le_of_eq ?_).trans H
      field_simp [hP₀.ne',hQ₀.ne',ne_of_gt (add_pos hP₀ hQ₀)]
      ring
    have hMul := mul_le_mul_of_nonneg_left (mul_le_mul hL hRel hDen.le (err_nonneg ω i))
      (show 0 ≤ 2*Real.pi by positivity)
    convert hMul using 1 <;> ring
  have hInv := inv_anti₀ (sq_pos_of_pos hA) (pow_le_pow_left₀ hA.le hC 2)
  unfold Strip.K gain
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInv (by positivity)) (by positivity)).trans_eq ?_
  change 4*Real.pi^2*(I^(-r)*(A^2)⁻¹) =
    (P*Q)^2*I^(-r-2)*(((1+P/Q)/(1-3/P^2))^2)
  rw [show -r-2 = -r + (-2:ℝ) by ring,Real.rpow_add hI,Real.rpow_neg hI.le (2:ℝ),Real.rpow_two]
  have hPQ : 0 < 1+P/Q := by positivity
  unfold A
  field_simp [hP₀.ne',hQ₀.ne',hI.ne',hDen.ne',hPQ.ne',Real.pi_ne_zero]
  ring

end KAM.III.Profile
