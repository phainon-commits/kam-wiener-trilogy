import KAM.III.ProfileClusterAsymptotic
import KAM.III.ProfileBudget

/-! Observation degree and retained central rows in the high-profile case. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II Filter Finset

theorem high_profile_observation {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ P : ℝ in atTop, ∀ {Q t : ℝ} {N : ℕ},
      P^(1.72:ℝ)/2 ≤ Q → 0 < t →
      gain r P Q ((N:ℝ)+1) < C (clusterBudget P Q t)*Q^(2-r) →
      let S := ⌈(A+2)*P^(1.0001:ℝ)⌉₊
      0 < S ∧ S ≤ N ∧ (S:ℝ) ≤ (A+3)*P^(1.0001:ℝ) ∧
      (⌊P^(0.8:ℝ)⌋₊ : ℕ) ≤ S := by
  have hLarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.02)).eventually
    (eventually_ge_atTop (2:ℝ))
  have hObs := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.0999)).eventually
    (eventually_gt_atTop (A+4))
  have hGrow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2.806)).eventually
    (eventually_ge_atTop (12:ℝ))
  filter_upwards [eventually_ge_atTop (1:ℝ),hLarge,hObs,hGrow] with P hP hLarge hObs hGrow
  intro Q t N hQ ht hGain
  let S := ⌈(A+2)*P^(1.0001:ℝ)⌉₊
  let k : ℝ := (N:ℝ)+1
  have hp := zero_lt_one.trans_le hP
  have hk := first_pos N
  have hQ₀ : 0 < Q := (by positivity : 0 < P^(1.72:ℝ)/2).trans_le hQ
  have hQ' : P^(1.7:ℝ) ≤ Q := by
    have H := mul_le_mul_of_nonneg_left hLarge (show 0≤P^(1.7:ℝ) by positivity)
    rw [← Real.rpow_add hp,show (1.7:ℝ)+0.02=1.72 by norm_num] at H
    exact ((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by nlinarith only [H])).trans hQ
  have hk' : P^(1.1:ℝ) < k := by
    by_contra! h
    have hQp := Real.rpow_le_rpow (by positivity : 0 ≤ P^(1.7:ℝ)) hQ' (by norm_num [r] : 0≤r)
    have hkp := Real.rpow_le_rpow_of_nonpos hk h (by norm_num [r] : -r-2≤0)
    have hDom : 12 ≤ P^2*Q^r*k^(-r-2) := by
      refine hGrow.trans ?_
      calc
        P^(2.806:ℝ) ≤ P^(2+(1.7:ℝ)*r+(1.1:ℝ)*(-r-2)) :=
          Real.rpow_le_rpow_of_exponent_le hP (by norm_num [r])
        _ = P^2*(P^(1.7:ℝ))^r*(P^(1.1:ℝ))^(-r-2) := by
          rw [← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,← Real.rpow_two P,
            ← Real.rpow_add hp,← Real.rpow_add hp]
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hQp (by positivity)) hkp (by positivity) (by positivity)
    have hC : C (clusterBudget P Q t) < 12 :=
      (C_le_mass (by unfold clusterBudget; positivity)).trans_lt mass_lt
    have hEq : gain r P Q k = (P^2*Q^r*k^(-r-2))*Q^(2-r) := by
      have H : Q^r*Q^(2-r)=Q^2 := by
        rw [← Real.rpow_add hQ₀,show r+(2-r)=2 by ring,Real.rpow_two]
      unfold gain
      calc
        _ = P^2*Q^2*k^(-r-2) := by ring
        _ = _ := by rw [← H]; ring
    rw [hEq] at hGain
    exact (not_lt_of_ge (hC.le.trans hDom)) (lt_of_mul_lt_mul_right hGain (by positivity))
  have hS₀ : (A+2)*P^(1.0001:ℝ) ≤ (S:ℝ) := Nat.le_ceil _
  have hS' := Nat.ceil_lt_add_one (show 0≤(A+2)*P^(1.0001:ℝ) by positivity)
  have hPpow := Real.one_le_rpow hP (by norm_num : 0≤(1.0001:ℝ))
  have hS₁ : (S:ℝ) ≤ (A+3)*P^(1.0001:ℝ) := by
    change (S:ℝ) < (A+2)*P^(1.0001:ℝ)+1 at hS'
    linarith only [hS',hPpow]
  have hSk : (S:ℝ) < k := by
    have H := mul_lt_mul_of_pos_right hObs (show 0<P^(1.0001:ℝ) by positivity)
    rw [← Real.rpow_add hp,show (0.0999:ℝ)+1.0001=1.1 by norm_num] at H
    exact (hS₁.trans (by linarith only [hPpow,H])).trans_lt hk'
  have hF : (⌊P^(0.8:ℝ)⌋₊:ℝ) ≤ (S:ℝ) := by
    have hExp : P^(0.8:ℝ) ≤ P^(1.0001:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
    refine (Nat.floor_le (by positivity)).trans (hExp.trans ?_)
    exact (le_mul_of_one_le_left (by positivity) (by linarith only [hA])).trans hS₀
  have hSn : S < N+1 := Nat.cast_lt.mp (show (S:ℝ) < ((N+1:ℕ):ℝ) by
    simpa only [Nat.cast_add,Nat.cast_one] using hSk)
  exact ⟨Nat.cast_pos.mp ((by positivity : 0 < (A+2)*P^(1.0001:ℝ)).trans_le hS₀),
    Nat.le_of_lt_succ hSn,hS₁,Nat.cast_le.mp hF⟩

end KAM.III.Profile
