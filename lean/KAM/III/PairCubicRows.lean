import KAM.III.PairCubicRecovery
import KAM.II.GcdReduceOld

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II

theorem pair_coprime {ω : ℝ} (u : CF.Pair ω) : Nat.gcd u.q u.Q = 1 := by
  have heR : (u.ε:ℝ)*((u.q:ℝ)*u.P-(u.Q:ℝ)*u.p)=1 := by
    linear_combination u.det + (u.Q:ℝ)*u.left + (u.q:ℝ)*u.right
  have he : u.ε*((u.q:ℤ)*u.P-(u.Q:ℤ)*u.p)=1 := by exact_mod_cast heR
  have h₁ : ((Nat.gcd u.q u.Q:ℕ):ℤ) ∣ (u.q:ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have h₂ : ((Nat.gcd u.q u.Q:ℕ):ℤ) ∣ (u.Q:ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hd : ((Nat.gcd u.q u.Q:ℕ):ℤ) ∣ (1:ℤ) := by
    rw [← he]
    exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)) _
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd)

theorem single_of_rows {ω : ℝ} (a : Assumptions ω 2 1 r 0) {N : ℕ} (w : Window ω N)
    {M : ℝ} (hM : 0 ≤ M)
    (hrows : ∀ j, CF.den a.irr j ≤ N →
      (Nat.gcd (CF.den a.irr j) w.P : ℝ)^2*(CF.pair a.irr j).W r ≤ M) :
    singleMaximum ω r w.P N ≤ M := by
  apply ciSup_le
  intro k
  have hk := Nat.le_of_lt_succ k.isLt
  rcases Nat.eq_zero_or_pos k.val with hk₀|hk₀
  · simpa only [hk₀,singletonWeight,K_zero,mul_zero] using hM
  rcases GcdReduce.rows a w.P hk₀ hk with hh|hh
  · apply hh.trans
    apply ciSup_le
    intro j
    unfold denominatorRow
    split
    · exact hrows _ (by assumption)
    · exact hM
  have hk₁ : (1:ℝ) ≤ k.val := Nat.one_le_cast.mpr hk₀
  have hR : (k.val:ℝ)^(4-r) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hk₁ (by norm_num [r] : 4-r≤0)
  have hg := hrows 0 (by rw [CF.den_zero]; omega)
  have h0 : (CF.pair a.irr 0).q = 1 := rfl
  simp only [CF.den_zero,Nat.gcd_one_left,Nat.cast_one,one_pow,one_mul,CF.Pair.W,h0,Real.one_rpow] at hg
  exact hh.trans (hR.trans ((one_le_pow₀ (Nat.one_le_cast.mpr ((CF.pair a.irr 0).hq.trans
    (CF.pair a.irr 0).hQ)) : (1:ℝ)≤((CF.pair a.irr 0).Q:ℝ)^2).trans hg))

theorem row_cap {ω : ℝ} (hw : Irrational ω) (i P : ℕ) {b : ℝ}
    (hnext : ((CF.den hw (i+1):ℕ):ℝ) ≤ 2*(CF.den hw i:ℝ)^b) :
    (Nat.gcd (CF.den hw i) P:ℝ)^2*(CF.pair hw i).W r ≤
      4*(CF.den hw i:ℝ)^(2*b+2-r) := by
  let q : ℝ := CF.den hw i
  have hq : 0 < q := (CF.pair hw i).qpos
  have hG : (Nat.gcd (CF.den hw i) P:ℝ) ≤ q := Nat.cast_le.mpr (Nat.le_of_dvd (CF.pair hw i).hq (Nat.gcd_dvd_left _ _))
  change ((Nat.gcd (CF.den hw i) P:ℝ)^2)*(q^(-r)*(CF.den hw (i+1):ℝ)^2) ≤ _
  calc
    _ ≤ q^2*(q^(-r)*(2*q^b)^2) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hG 2)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnext 2) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      rw [show (2*q^b)^2=4*q^(2*b) by rw [mul_comm (2:ℝ) b,Real.rpow_mul hq.le,Real.rpow_two]; ring]
      rw [show q^2*(q^(-r)*(4*q^(2*b)))=4*(q^(2:ℝ)*q^(-r)*q^(2*b)) by rw [Real.rpow_two]; ring]
      rw [← Real.rpow_add hq,← Real.rpow_add hq]
      congr 2
      ring

end KAM.III.History
