import KAM.III.BandBudget

/-! Earlier pairs, the present record and the entire delayed future are
handled at a common scale. -/
noncomputable section
namespace KAM.III.Bands
open KAM.I KAM.I.Strip KAM.II
variable {ω S d δ : ℝ} {hw : Irrational ω}

theorem all_records (h : SparsePairs hw) (j i : ℕ)
    (hs : 0 < S) (hS : S ≤ h.Q j) (hb : Budget (h.P j) S d δ) :
    (CF.den hw (i+1):ℝ)^2 * (S^d * (max S (CF.den hw i:ℝ))^(-r)) ≤
      4 * (h.P j:ℝ)^δ := by
  have hp : (1:ℝ) ≤ h.P j := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hq : (0:ℝ) < CF.den hw i := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  rcases lt_trichotomy i (h.index j+1) with hi|hi|hi
  · have hU : (CF.den hw i:ℝ) ≤ h.U j := Nat.cast_le.mpr (den_mono hw (by omega : i ≤ h.index j))
    have hP : (CF.den hw (i+1):ℝ) ≤ h.P j :=
      Nat.cast_le.mpr (den_mono hw (show i+1 ≤ h.index j+1 by omega))
    exact first_record hp hs hq hb (hU.trans (Slow.half_scale h j).1)
      (by positivity) hP (h.successor_cap i)
  · subst i
    exact second_record hp hs hb (Q := h.Q j) (by positivity) (h.Q_bounds j).2
  · have he := h.tail_after_Q j i (by omega)
    have hQP : (h.P j:ℝ) ≤ h.Q j := Nat.cast_le.mpr
      (den_mono hw (show h.index j+1 ≤ h.index j+2 by omega))
    have hQ := hs.trans_le hS
    have hpo := zero_lt_one.trans_le hp
    have hu : S ≤ (CF.den hw i:ℝ) :=
      hS.trans (Nat.cast_le.mpr (den_mono hw (show h.index j+2 ≤ i by omega)))
    rw [max_eq_right hu]
    calc
      _ = (CF.pair hw i).W r * S^d := by
        change _ = (CF.den hw i:ℝ)^(-r)*(CF.den hw (i+1):ℝ)^2 * S^d
        ring
      _ ≤ 4*(h.Q j:ℝ)^(2-r)*(h.Q j:ℝ)^d :=
        mul_le_mul he (Real.rpow_le_rpow hs.le hS hb.lo) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc,← Real.rpow_add hQ,show 2-r+d=2+d-r by ring]
        refine mul_le_mul_of_nonneg_left (le_trans ?_
          (Real.rpow_le_rpow_of_exponent_le hp hb.late)) (by norm_num)
        exact Real.rpow_le_rpow_of_nonpos hpo hQP (by unfold r; linarith [hb.hi])

theorem all_point (h : SparsePairs hw) (j : ℕ)
    (hs : 0 < S) (hS : S ≤ h.Q j) (hb : Budget (h.P j) S d δ)
    (k : ℕ) (hk : 0 < k) :
    (chord ω k)⁻¹ ^ 2 ≤ 4 * (h.P j:ℝ)^δ * S^(r-d) * (1+(k:ℝ)/S)^r := by
  obtain ⟨i,hi,hi'⟩ := CF.bracket hw hk
  let q : ℝ := CF.den hw i
  let p : ℝ := h.P j
  have ht := High.before_den hw hk hi'
  have he := all_records h j i hs hS hb
  have hy : 0 < max S q := lt_max_of_lt_left hs
  have hly : max S q ≤ S*(1+(k:ℝ)/S) := by
    have hx : S*((k:ℝ)/S) = k := by field_simp
    rw [mul_add,mul_one,hx]
    exact max_le (le_add_of_nonneg_right (by positivity))
      ((Nat.cast_le.mpr hi).trans (le_add_of_nonneg_left hs.le))
  have ht' : 0 < S^d := Real.rpow_pos_of_pos hs _
  have hr : 0 ≤ r := by norm_num [r]
  have hu : 0 < p := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hy' : 0 < 1+(k:ℝ)/S := by positivity
  change _ * (S^d*(max S q)^(-r)) ≤ 4*p^δ at he
  rw [Real.rpow_neg hy.le,← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  apply ht.trans
  rw [← le_div_iff₀ ht'] at he
  refine he.trans ?_
  calc
    _ ≤ 4*p^δ * (S*(1+(k:ℝ)/S))^r / S^d := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le hly hr) (by positivity)) ht'.le
    _ = _ := by
      rw [Real.mul_rpow hs.le hy'.le,Real.rpow_sub hs]
      unfold p
      ring

theorem all_prefix (h : SparsePairs hw) (j : ℕ)
    (hs : 0 < S) (hS : S ≤ h.Q j) (hb : Budget (h.P j) S d δ) :
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω S M r ∧
      M^2 * S^(d-r) ≤ 4*spacingConstant * (h.P j:ℝ)^δ := by
  have hp : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  obtain ⟨m,hm,hm',he⟩ := Slow.prefix_of_point hw hs (by positivity) (by norm_num [r])
    (all_point h j hs hS hb)
  refine ⟨m,hm,hm',le_of_eq ?_⟩
  rw [he,← mul_assoc spacingConstant, mul_assoc _ (S^(r-d)), ← Real.rpow_add hs,
    show r-d+(d-r)=0 by ring,Real.rpow_zero]
  ring

end KAM.III.Bands
