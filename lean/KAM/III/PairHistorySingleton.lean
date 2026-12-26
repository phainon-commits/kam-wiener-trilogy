import KAM.III.PairHistoryPast

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II

theorem history_window {ω : ℝ} (hw : Irrational ω)
    (hR : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i)
    (hB : ∀ j, (blocks j).before =
      ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩)
    (j : ℕ) {N : ℕ} (hPk : (blocks j).P.curr ≤ N+1) (hkQ : 8*(N+1)<(blocks j).Q.curr) :
    (window hw N).u = CF.pair hw (uIndex j+1) := by
  let w := window hw N
  obtain ⟨v,i,he⟩ := w.genuine
  have hh : v=hw := Subsingleton.elim _ _
  subst v
  have h₁ := w.lo
  have h₂ := w.hi
  change w.u.q ≤ _ at h₁
  change _ < w.u.Q at h₂
  rw [he] at h₁ h₂
  obtain ⟨hP,hQ⟩ := block_PQ hw hR hB j
  rw [hP] at hPk
  rw [hQ] at hkQ
  have hm : i=uIndex j+1 := by
    rcases lt_trichotomy i (uIndex j+1) with hi|hi|hi
    · exfalso
      have h := den_mono hw ((show i+1 ≤ uIndex j+1 by omega))
      change 8*(N+1) < CF.den hw (i+1) at h₂
      omega
    · exact hi
    · exfalso
      have h := den_mono hw (show uIndex j+2 ≤ i by omega)
      change CF.den hw i ≤ 8*(N+1) at h₁
      omega
  exact he.trans (congrArg (CF.pair hw) hm)

theorem singleton_cap {ω : ℝ} (hw : Irrational ω) (hstart : CF.den hw 1=1)
    (hR : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i)
    (hB : ∀ j, (blocks j).before =
      ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩)
    (j : ℕ) {N : ℕ} (hPk : (blocks j).P.curr ≤ N+1) (hkQ : 8*(N+1)<(blocks j).Q.curr) :
    singleMaximum ω r (window hw N).P N ≤ 8*((blocks j).P.curr:ℝ)^(0.43:ℝ) := by
  let a : Assumptions ω 2 1 r 0 := ⟨hw,by norm_num,by norm_num,history_dioph hw hstart hR hB,
    by norm_num [r],le_rfl,by norm_num [r]⟩
  let w := window hw N
  let b := blocks j
  let p := (b.P.curr:ℝ)
  have hp₁ : 1 ≤ p := Nat.one_le_cast.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have hp₀ := zero_lt_one.trans_le hp₁
  have hP43 : 1 ≤ p^(0.43:ℝ) := Real.one_le_rpow hp₁ (by norm_num)
  have hU : b.U.curr = CF.den hw (uIndex j) := congrArg DenState.curr (block_U hw hR hB j)
  obtain ⟨hP,hQ⟩ := block_PQ hw hR hB j
  have he := history_window hw hR hB j hPk hkQ
  have hwP : w.P = b.P.curr := (congrArg CF.Pair.q he).trans hP.symm
  apply single_of_rows a w (by positivity)
  intro i hi
  change CF.den hw i ≤ N at hi
  change (Nat.gcd (CF.den hw i) w.P:ℝ)^2*(CF.pair hw i).W r ≤ _
  rw [hwP]
  by_cases hOld : i ≤ pastIndex j
  · have hPast := history_past_bound hw hR hB j
    have hq := (Nat.cast_le.mpr (den_mono hw hOld)).trans hPast
    have hcap : (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ)^(2:ℝ) := by
      rcases Nat.eq_zero_or_pos i with rfl|hi₀
      · rw [hstart,CF.den_zero]; norm_num
      · exact history_step_bound hw hR hB hi₀
    exact (history_old_row hw b hq hcap).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num : (0.33:ℝ)≤0.43)) (by norm_num))
  by_cases hMid : i < uIndex j
  · have hc := history_ordinary_between hw hR (lt_of_not_ge hOld) hMid
    have hrow := row_cap hw i b.P.curr (b := 1) (by simpa only [Real.rpow_one] using hc)
    rw [show (2:ℝ)*1+2-r=4-r by ring] at hrow
    have hsmall := Real.rpow_le_one_of_one_le_of_nonpos (Fixed.Pge hw i) (by norm_num [r] : 4-r≤0)
    exact hrow.trans ((mul_le_mul_of_nonneg_left hsmall (by norm_num)).trans
      (by nlinarith only [hP43]))
  have hi' : i ≤ uIndex j+1 := by
    by_contra! hh
    have hlarge := den_mono hw (show uIndex j+2 ≤ i by omega)
    rw [← hQ] at hlarge
    omega
  have hh : i=uIndex j ∨ i=uIndex j+1 := by omega
  rcases hh with rfl|rfl
  · let v := CF.pair hw (uIndex j)
    have hg : Nat.gcd (CF.den hw (uIndex j)) b.P.curr = 1 := by
      rw [hP]
      exact pair_coprime v
    have hu₀ := v.qpos
    have hu₁ := Fixed.Pge hw (uIndex j)
    have hcap := history_step_bound hw hR hB (show 1≤uIndex j by unfold uIndex; have := words_length j; omega)
    have hW := W_of_successor hw (uIndex j) hcap
    rw [show (2:ℝ)*2-r=4-r by ring] at hW
    simp only [hg,Nat.cast_one,one_pow,one_mul]
    exact hW.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hu₁
      (by norm_num [r])) (by norm_num)).trans (by nlinarith only [hP43]))
  · rw [← hP,Nat.gcd_self]
    change p^2*((CF.den hw (uIndex j+1):ℝ)^(-r)*(CF.den hw (uIndex j+2):ℝ)^2) ≤ _
    rw [← hP,← hQ]
    change p^2*(p^(-r)*(b.Q.curr:ℝ)^2) ≤ _
    have hrow := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) b.Q_bounds.2 2) (show 0 ≤ p^2*p^(-r) by positivity)
    rw [mul_assoc] at hrow
    refine hrow.trans ?_
    rw [show (p^2*p^(-r))*((2*p^(1.72:ℝ))^2) = 4*((p^(2:ℝ)*p^(-r))*p^(1.72+1.72:ℝ)) by
      rw [Real.rpow_add hp₀,Real.rpow_two]; ring,
      ← Real.rpow_add hp₀,← Real.rpow_add hp₀,
      show (2:ℝ)+(-r)+(1.72+1.72)=0.43 by norm_num [r]]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end KAM.III.History
