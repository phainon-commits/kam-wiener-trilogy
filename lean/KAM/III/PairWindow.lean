import KAM.III.PairCurvature
import KAM.II.ArithmeticBase

noncomputable section
namespace KAM.III.SparsePairs
open KAM.I KAM.II
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)

include h in
theorem envelope_mono_time {k t u : ℝ} (hk : 0 < k) (ht : t ≤ u)
    {n : ℕ} (hp : Fixed.P hw n ≤ k) (hq : k ≤ Fixed.Q hw n) (hu : u ≤ 1/4) :
    envelope hw k t ≤ envelope hw k u := by
  rw [h.envelope_block hk (ht.trans hu) hp hq,h.envelope_block hk hu hp hq]
  unfold active
  have hW := (CF.pair hw n).W_pos r
  apply max_le_max _ le_rfl
  gcongr
  unfold gain
  positivity

theorem bracket_unique {i j k : ℕ}
    (hi : CF.den hw i ≤ k) (hi' : k < CF.den hw (i+1))
    (hj : CF.den hw j ≤ k) (hj' : k < CF.den hw (j+1)) : i=j := by
  rcases lt_trichotomy i j with hm|hm|hm
  · exact False.elim ((not_le_of_gt hi') ((KAM.II.den_mono hw hm).trans hj))
  · exact hm
  · exact False.elim ((not_le_of_gt hj') ((KAM.II.den_mono hw hm).trans hi))

include h in
theorem ordinary_envelope {n N : ℕ} {t : ℝ} (ht : t ≤ 1/4)
    (hp : Fixed.P hw n ≤ (N:ℝ)+1) (hq : (N:ℝ)+1 ≤ Fixed.Q hw n)
    (hQ : Fixed.Q hw n ≤ 2*Fixed.P hw n) :
    envelope hw ((N:ℝ)+1) t ≤ 2*envelope hw ((N:ℝ)+1) 0 := by
  have h0 := first_pos N
  rw [h.envelope_block h0 ht hp hq,h.envelope_block h0 (by norm_num) hp hq]
  let p := Fixed.P hw n
  let k := (N:ℝ)+1
  let W := (CF.pair hw n).W r
  have hh : t*k*W ≤ 2 := by
    calc
      _ ≤ (1/4:ℝ)*(2*p)*W := mul_le_mul_of_nonneg_right
        (mul_le_mul ht (hq.trans hQ) h0.le (by norm_num)) ((CF.pair hw n).W_pos r).le
      _ = (1/2:ℝ)*(p*W) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (h.W_budget n) (by norm_num : (0:ℝ)≤1/2)).trans_eq (by norm_num)
  have hsq : Real.sqrt (t*k*W) ≤ 2 := by
    have hh' := Real.sqrt_le_sqrt (hh.trans (by norm_num : (2:ℝ)≤2^2))
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ)≤2)] at hh'
  unfold active
  simp only [zero_mul,Real.sqrt_zero,max_eq_left (show (0:ℝ)≤1 by norm_num),mul_one]
  apply max_le
  · exact (mul_le_mul_of_nonneg_left (max_le (by norm_num) hsq) (by unfold gain; positivity)).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
  · refine (le_max_right _ _).trans (le_mul_of_one_le_left ?_ (by norm_num))
    exact (Fixed.star_pos hw (by simpa using h.data.bdd) n).le.trans (le_max_right _ _)

theorem gain_U_late (j : ℕ) {k t : ℝ} (ht : t ≤ 1/4)
    (hu : (h.U j:ℝ) ≤ k) (hk : k ≤ h.P j) (hkp : (h.P j:ℝ) ≤ 8*k) :
    active hw k t (h.index j) ≤ 8^(r+1)*(CF.pair hw (h.index j+1)).W r := by
  let u : ℝ := h.U j
  let p : ℝ := h.P j
  let q : ℝ := h.Q j
  have hu₀ : 0 < u := Nat.cast_pos.mpr (den_pos hw _)
  have hp₀ : 0 < p := Nat.cast_pos.mpr (den_pos hw _)
  have hk₀ := hu₀.trans_le hu
  have hu₁ : u ≤ p := hu.trans hk
  have hpq : p ≤ q := Nat.cast_le.mpr (KAM.II.den_mono hw (Nat.le_succ _))
  let W := (CF.pair hw (h.index j)).W r
  have hK : 1 ≤ k/u := (one_le_div hu₀).2 hu
  have hb : t*k*W ≤ k/u := by
    apply (le_div_iff₀ hu₀).2
    calc
      _ = k*(t*(u*W)) := by ring
      _ ≤ k*((1/4:ℝ)*4) := mul_le_mul_of_nonneg_left
        (mul_le_mul ht (h.W_budget _) (mul_nonneg hu₀.le ((CF.pair hw _).W_pos r).le)
          (by norm_num)) hk₀.le
      _ = _ := by ring
  have hh : Real.sqrt (t*k*W) ≤ k/u :=
    (Real.sqrt_le_sqrt hb).trans (by
      have he := Real.sqrt_le_sqrt (show k/u ≤ (k/u)^2 by
        rw [pow_two]; exact le_mul_of_one_le_right (zero_le_one.trans hK) hK)
      simpa only [Real.sqrt_sq (zero_le_one.trans hK)] using he)
  have hpow : k^(-r-1) ≤ (p/8)^(-r-1) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num [r])
  change gain r u p k * max 1 (Real.sqrt (t*k*W)) ≤ 8^(r+1)*(p^(-r)*q^2)
  calc
    _ ≤ gain r u p k*(k/u) :=
      mul_le_mul_of_nonneg_left (max_le hK hh) (by unfold gain; positivity)
    _ = u*p^2*k^(-r-1) := by
      unfold gain
      rw [show (u*p)^2*k^(-r-2)*(k/u)=u*p^2*(k^(-r-2)*k) from by field_simp [hu₀.ne']]
      congr 1
      calc
        _ = k^(-r-2)*k^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hk₀]; congr 1; ring
    _ ≤ p*p^2*(p/8)^(-r-1) := by gcongr
    _ = 8^(r+1)*(p^(-r)*p^2) := by
      have he : p*p^(-r-1)=p^(-r) := by
        calc
          _ = p^(1:ℝ)*p^(-r-1) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hp₀]; congr 1; ring
      rw [Real.div_rpow hp₀.le (by norm_num),
        show (8:ℝ)^(-r-1)=(8^(r+1))⁻¹ by rw [show -r-1=-(r+1) by ring,Real.rpow_neg (by norm_num)],
        div_inv_eq_mul]
      rw [show p*p^2*(p^(-r-1)*8^(r+1))=8^(r+1)*((p*p^(-r-1))*p^2) by ring,he]
    _ ≤ _ := by gcongr

end KAM.III.SparsePairs

