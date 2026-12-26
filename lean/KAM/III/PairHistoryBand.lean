import KAM.III.PairQuietPrefix
import KAM.III.BandJets
import KAM.III.HighBand

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II KAM.III.Slow KAM.III.Bands KAM.III.High
open Wiener (X proj)

variable {ω : ℝ} {hw : Irrational ω} (h : Realization hw)
include h

theorem Realization.high_prefix (j : ℕ) {S : ℝ} (hs : 0 < S)
    (hS : S ≤ ((blocks j).P.curr:ℝ)^(0.71:ℝ)) :
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω S M 8 ∧ M^2=spacingConstant*((blocks j).P.curr:ℝ)^2 := by
  let b := blocks j
  have hp : (1:ℝ) ≤ b.P.curr := Nat.one_le_cast.mpr (b.P_valid.1.trans_le b.P_valid.2)
  refine prefix_of_point hw hs (by positivity) (by norm_num) ?_
  intro i hi
  by_cases he : i < b.P.curr
  · have hiP : i < CF.den hw (uIndex j+1) := by rwa [← h.P j]
    have hb := High.before_den hw hi hiP
    rw [← h.P j] at hb
    exact hb.trans (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow
      (le_add_of_nonneg_right (by positivity)) (by norm_num)))
  · exact (h.global_point i hi).trans (high_cross hp hs hS (Nat.cast_le.mpr (le_of_not_gt he)))

theorem Realization.all_records (j i : ℕ) {S d δ : ℝ}
    (hs : 0 < S) (hS : S ≤ (blocks j).Q.curr) (hb : Budget (blocks j).P.curr S d δ) :
    (CF.den hw (i+1):ℝ)^2 * (S^d*(max S (CF.den hw i:ℝ))^(-r)) ≤
      4*((blocks j).P.curr:ℝ)^δ := by
  let b := blocks j
  let p := (b.P.curr:ℝ)
  let q := (b.Q.curr:ℝ)
  let n := uIndex j+1
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have hi₀ : (0:ℝ) < CF.den hw i := (CF.pair hw i).qpos
  rcases lt_trichotomy i n with hi|hi|hi
  · have hUi : i ≤ uIndex j := by unfold n at hi; omega
    have hiP : i+1 ≤ uIndex j+1 := by omega
    have hU : (CF.den hw i:ℝ) ≤ b.U.curr := by rw [h.U j]; exact Nat.cast_le.mpr (den_mono hw hUi)
    have hP : (CF.den hw (i+1):ℝ) ≤ b.P.curr := by rw [h.P j]; exact Nat.cast_le.mpr (den_mono hw hiP)
    have hUP : (b.U.curr:ℝ) ≤ p^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by positivity) (by positivity)).2 b.P_ge_square
    have hcap : (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ)^(2:ℝ) := by
      rcases Nat.eq_zero_or_pos i with rfl|hi'
      · rw [h.initial,CF.den_zero]; norm_num
      · exact history_step_bound hw h.recurrence h.before hi'
    exact first_record hp hs hi₀ hb (hU.trans hUP) (by positivity) hP hcap
  · subst i
    change (CF.den hw (uIndex j+2):ℝ)^2 * (S^d*(max S (CF.den hw (uIndex j+1):ℝ))^(-r)) ≤ _
    rw [← h.P j,← h.Q j]
    exact second_record hp hs hb (Q := q) (by positivity) b.Q_bounds.2
  · have he := history_future hw h.recurrence h.before j i hi
    change (CF.pair hw i).W r ≤ 4*(CF.den hw (uIndex j+2):ℝ)^(2-r) at he
    rw [← h.Q j] at he
    have hQP : p ≤ q := Nat.cast_le.mpr b.Q_valid.2
    have hq₀ := hs.trans_le hS
    have hpo := zero_lt_one.trans_le hp
    have hu : S ≤ (CF.den hw i:ℝ) := hS.trans (by
      rw [h.Q j]
      exact Nat.cast_le.mpr (den_mono hw (show uIndex j+2 ≤ i by unfold n at hi; omega)))
    rw [max_eq_right hu]
    calc
      _ = (CF.pair hw i).W r*S^d := by
        change _ = (CF.den hw i:ℝ)^(-r)*(CF.den hw (i+1):ℝ)^2*S^d
        ring
      _ ≤ 4*q^(2-r)*q^d := mul_le_mul he (Real.rpow_le_rpow hs.le hS hb.lo) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc,← Real.rpow_add hq₀,show 2-r+d=2+d-r by ring]
        refine mul_le_mul_of_nonneg_left (le_trans ?_
          (Real.rpow_le_rpow_of_exponent_le hp hb.late)) (by norm_num)
        exact Real.rpow_le_rpow_of_nonpos hpo hQP (by unfold r; linarith [hb.hi])

theorem Realization.all_point (j : ℕ) {S d δ : ℝ}
    (hs : 0 < S) (hS : S ≤ (blocks j).Q.curr) (hb : Budget (blocks j).P.curr S d δ)
    (k : ℕ) (hk : 0 < k) :
    (chord ω k)⁻¹ ^ 2 ≤ 4*((blocks j).P.curr:ℝ)^δ*S^(r-d)*(1+(k:ℝ)/S)^r := by
  obtain ⟨i,hi,hi'⟩ := CF.bracket hw hk
  let q : ℝ := CF.den hw i
  let p : ℝ := (blocks j).P.curr
  have ht := High.before_den hw hk hi'
  have he := h.all_records j i hs hS hb
  have hy : 0 < max S q := lt_max_of_lt_left hs
  have hly : max S q ≤ S*(1+(k:ℝ)/S) := by
    have hx : S*((k:ℝ)/S)=k := by field_simp
    rw [mul_add,mul_one,hx]
    exact max_le (le_add_of_nonneg_right (by positivity))
      ((Nat.cast_le.mpr hi).trans (le_add_of_nonneg_left hs.le))
  have ht' : 0 < S^d := Real.rpow_pos_of_pos hs _
  have hr : 0 ≤ r := by norm_num [r]
  have hy' : 0 < 1+(k:ℝ)/S := by positivity
  change _ * (S^d*(max S q)^(-r)) ≤ 4*p^δ at he
  rw [Real.rpow_neg hy.le,← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  apply ht.trans
  rw [← le_div_iff₀ ht'] at he
  refine he.trans ?_
  calc
    _ ≤ 4*p^δ*(S*(1+(k:ℝ)/S))^r/S^d :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le hly hr) (by positivity)) ht'.le
    _ = _ := by
      rw [Real.mul_rpow hs.le hy'.le,Real.rpow_sub hs]
      unfold p
      ring

theorem Realization.all_prefix (j : ℕ) {S d δ : ℝ}
    (hs : 0 < S) (hS : S ≤ (blocks j).Q.curr) (hb : Budget (blocks j).P.curr S d δ) :
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω S M r ∧
      M^2*S^(d-r) ≤ 4*spacingConstant*((blocks j).P.curr:ℝ)^δ := by
  have hp : 0 < ((blocks j).P.curr:ℝ) := Nat.cast_pos.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  obtain ⟨m,hm,hm',he⟩ := prefix_of_point hw hs (by positivity) (by norm_num [r]) (h.all_point j hs hS hb)
  refine ⟨m,hm,hm',le_of_eq ?_⟩
  rw [he,← mul_assoc spacingConstant,mul_assoc _ (S^(r-d)),← Real.rpow_add hs,
    show r-d+(d-r)=0 by ring,Real.rpow_zero]
  ring

end KAM.III.History
