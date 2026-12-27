import KAM.III.BandRecords
import KAM.Supplement.WideTail

/-! Band records with a finite initial prefix and a bounded delay. -/
noncomputable section
namespace KAM.III.Bands

open KAM.I KAM.I.Strip KAM.II
variable {ω S d δ : ℝ} {hw : Irrational ω}

def BudgetR (p S d δ : ℝ) : Prop :=
  Budget p S d δ ∧ (High.M p ≤ S ∨ 0.0000002 ≤ δ)

theorem tail_budgetR {p S : ℝ} (h : High.M p ≤ S) : BudgetR p S 0 (-1.5571) :=
  ⟨tail_budget h,Or.inl h⟩

theorem curvature_budgetR {p S : ℝ} : BudgetR p S 2 0.495 :=
  ⟨curvature_budget,Or.inr (by norm_num)⟩

theorem third_budgetR {p S : ℝ} : BudgetR p S 3 1.43 :=
  ⟨third_budget,Or.inr (by norm_num)⟩

private theorem first_prefix_recordR {p q y H : ℝ} (hp : 1 ≤ p) (hs : 0 < S)
    (hq : 1 ≤ q) (hsmall : H ≤ p^(0.0000001:ℝ))
    (hy : 0 ≤ y) (hyH : y ≤ H) (hb : BudgetR p S d δ) :
    y^2*(S^d*(max S q)^(-r)) ≤ 4*p^δ := by
  have hp₀ := zero_lt_one.trans_le hp
  have hq₀ := zero_lt_one.trans_le hq
  have hrd : d ≤ r := by unfold r; linarith [hb.1.hi]
  have hy₀ := pow_le_pow_left₀ hy (hyH.trans hsmall) 2
  rw [← Real.rpow_two (p^(0.0000001:ℝ)),← Real.rpow_mul hp₀.le] at hy₀
  rcases hb.2 with hbS|hbδ
  · have he : 2+0.71*(d-r) ≤ δ := by
      rcases hb.1.first with ⟨_,h⟩|⟨_,h⟩
      · exact h
      · linarith only [h,hrd]
    have hy₂ := hy₀.trans (Real.rpow_le_rpow_of_exponent_le hp
      (show (0.0000001:ℝ)*2 ≤ 2 by norm_num))
    have hM : 0 < High.M p := Real.rpow_pos_of_pos hp₀ _
    calc
      _ ≤ p^(2:ℝ)*S^(d-r) := mul_le_mul hy₂ (ratio_right hs (by norm_num [r]) _ _)
        (by positivity) (by positivity)
      _ ≤ p^(2:ℝ)*(High.M p)^(d-r) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hM hbS (sub_nonpos.mpr hrd)) (by positivity)
      _ = p^(2+0.71*(d-r)) := by unfold High.M; rw [← Real.rpow_mul hp₀.le,← Real.rpow_add hp₀]
      _ ≤ p^δ := Real.rpow_le_rpow_of_exponent_le hp he
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)
  · have hrq : q^(d-r) ≤ 1 := by
      have hh := Real.rpow_le_rpow_of_exponent_le hq (sub_nonpos.mpr hrd)
      rwa [Real.rpow_zero] at hh
    calc
      _ ≤ p^((0.0000001:ℝ)*2)*q^(d-r) := mul_le_mul hy₀
        (ratio_left hs hq₀ hb.1.lo hrd) (by positivity) (by positivity)
      _ ≤ p^δ * 1 := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hp (by linarith only [hbδ]))
        hrq (by positivity) (by positivity)
      _ ≤ _ := by rw [mul_one]; exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem all_recordsR (h : ReadyPairs hw) (j i : ℕ)
    (hs : 0 < S) (hS : S ≤ h.Q j) (hb : BudgetR (h.P j) S d δ) :
    (CF.den hw (i+1):ℝ)^2 * (S^d * (max S (CF.den hw i:ℝ))^(-r)) ≤
      4 * (h.P j:ℝ)^δ := by
  have hp : (1:ℝ) ≤ h.P j := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hq₁ : (1:ℝ) ≤ CF.den hw i := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hq : (0:ℝ) < CF.den hw i := zero_lt_one.trans_le hq₁
  rcases lt_trichotomy i (h.index j+1) with hi|hi|hi
  · have hU : (CF.den hw i:ℝ) ≤ h.U j := Nat.cast_le.mpr (den_mono hw (by omega : i ≤ h.index j))
    have hP : (CF.den hw (i+1):ℝ) ≤ h.P j := Nat.cast_le.mpr
      (den_mono hw (show i+1 ≤ h.index j+1 by omega))
    rcases h.successor_split i with hSharp|hH
    · have hhalf : (h.U j:ℝ) ≤ (h.P j:ℝ)^(1/2:ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast (h.P_bounds j).1)
      exact first_record hp hs hq hb.1 (hU.trans hhalf) (by positivity) hP hSharp
    · exact first_prefix_recordR hp hs hq₁ (h.H_small j) (by positivity) hH hb
  · subst i
    exact second_record hp hs hb.1 (Q:=h.Q j) (by positivity) (h.Q_bounds j).2
  · have he := h.tail_after_Q j i (by omega)
    have hQP : (h.P j:ℝ) ≤ h.Q j := Nat.cast_le.mpr (den_mono hw (Nat.le_succ _))
    have hQ := hs.trans_le hS
    have hpo := zero_lt_one.trans_le hp
    have hH : 0 ≤ h.H := zero_le_one.trans h.H_ge
    have hu : S ≤ (CF.den hw i:ℝ) :=
      hS.trans (Nat.cast_le.mpr (den_mono hw (show h.index j+2 ≤ i by omega)))
    rw [max_eq_right hu]
    calc
      _ = (CF.pair hw i).W r*S^d := by
        change _ = (CF.den hw i:ℝ)^(-r)*(CF.den hw (i+1):ℝ)^2*S^d
        ring
      _ ≤ 4*h.H*(h.Q j:ℝ)^(2-r)*(h.Q j:ℝ)^d :=
        mul_le_mul he (Real.rpow_le_rpow hs.le hS hb.1.lo) (by positivity) (by positivity)
      _ = 4*(h.H*(h.Q j:ℝ)^(2+d-r)) := by
        rw [mul_assoc (4*h.H),← Real.rpow_add hQ,show 2-r+d=2+d-r by ring]
        ring
      _ ≤ 4*((h.P j:ℝ)^(0.0000001:ℝ)*(h.P j:ℝ)^(2+d-r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (h.H_small j)
          (Real.rpow_le_rpow_of_nonpos hpo hQP (by unfold r; linarith only [hb.1.hi]))
          (by positivity) (by positivity)) (by norm_num)
      _ ≤ _ := by
        rw [← Real.rpow_add hpo]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp
          (by linarith only [hb.1.second])) (by norm_num)

theorem all_pointR (h : ReadyPairs hw) (j : ℕ)
    (hs : 0 < S) (hS : S ≤ h.Q j) (hb : BudgetR (h.P j) S d δ)
    (k : ℕ) (hk : 0 < k) :
    (chord ω k)⁻¹ ^ 2 ≤ 4 * (h.P j:ℝ)^δ * S^(r-d) * (1+(k:ℝ)/S)^r := by
  obtain ⟨i,hi,hi'⟩ := CF.bracket hw hk
  let q : ℝ := CF.den hw i
  let p : ℝ := h.P j
  have ht := High.before_den hw hk hi'
  have he := all_recordsR h j i hs hS hb
  have hy : 0 < max S q := lt_max_of_lt_left hs
  have hly : max S q ≤ S*(1+(k:ℝ)/S) := by
    have hx : S*((k:ℝ)/S) = k := by field_simp
    rw [mul_add,mul_one,hx]
    exact max_le (le_add_of_nonneg_right (by positivity))
      ((Nat.cast_le.mpr hi).trans (le_add_of_nonneg_left hs.le))
  have ht' : 0 < S^d := Real.rpow_pos_of_pos hs _
  have hr : 0 ≤ r := by norm_num [r]
  have hu : 0 < p := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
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

theorem all_prefixR (h : ReadyPairs hw) (j : ℕ)
    (hs : 0 < S) (hS : S ≤ h.Q j) (hb : BudgetR (h.P j) S d δ) :
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω S M r ∧
      M^2 * S^(d-r) ≤ 4*spacingConstant * (h.P j:ℝ)^δ := by
  have hp : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  obtain ⟨m,hm,hm',he⟩ := Slow.prefix_of_point hw hs (by positivity) (by norm_num [r])
    (all_pointR h j hs hS hb)
  refine ⟨m,hm,hm',le_of_eq ?_⟩
  rw [he,← mul_assoc spacingConstant, mul_assoc _ (S^(r-d)), ← Real.rpow_add hs,
    show r-d+(d-r)=0 by ring,Real.rpow_zero]
  ring

end KAM.III.Bands
