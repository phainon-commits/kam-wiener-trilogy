import KAM.II.FixedBase
import KAM.II.EnvelopeCurvature

/-! Comparison of curvature with the finite list of convergent
weights. The first repeated denominator, if present, causes no loss. -/
noncomputable section
namespace KAM.II.Fixed
open I I.Strip

variable {ω τ γ r s : ℝ} {N i n : ℕ}

theorem weight_D (hw : Irrational ω) (r : ℝ) (j : ℕ) :
    D hw r j = (P hw j)^2*(CF.pair hw j).W r := by
  rw [D,sub_eq_add_neg,Real.rpow_add (Ppos hw j),Real.rpow_two,CF.Pair.W,mul_assoc]
  rfl

theorem all_W (hw : Irrational ω) (r : ℝ) (j : ℕ) :
    (CF.pair hw j).W r ≤ (2*Real.pi)^2*K ω r (CF.den hw j) := by
  let u := CF.pair hw j
  rcases u.hQ.eq_or_lt with he|he
  · have hs : (u.step hw).q < (u.step hw).Q := u.step_strict hw
    have hu : u.W r ≤ (u.step hw).W r := by
      rw [CF.Pair.W,CF.Pair.W,he]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.Qpos.le
        (Nat.cast_le.mpr hs.le) _) (by positivity)
    apply hu.trans
    change _ ≤ _*K ω r u.q
    rw [he]
    exact (u.step hw).W_le_K hs _
  exact u.W_le_K he _

theorem den_below (hw : Irrational ω) (hi : 0 < i)
    (hn : i < CF.den hw (n+1)) : ∃ j, j ≤ n ∧ CF.den hw j ≤ i ∧ i < CF.den hw (j+1) := by
  obtain ⟨j,ha,hb⟩ := CF.bracket hw hi
  have ht : j < n+1 := lt_of_not_ge fun hu => hn.not_ge ((den_mono hw hu).trans ha)
  exact ⟨j,Nat.le_of_lt_succ ht,ha,hb⟩

theorem old_compare (a : Assumptions ω τ γ r s) (hw : Irrational ω)
    (hi : 0 < i) (hn : i < CF.den hw (n+1)) :
    (i:ℝ)^2*K ω r i ≤ cap hw r n := by
  obtain ⟨j,hj,hl,hu⟩ := den_below hw hi hn
  let u := CF.pair hw j
  have hq : u.q ≤ i := hl
  have he : u.q < u.Q := hl.trans_lt hu
  have hc := u.chord_best he hi hu
  have hp := chord_pos hw (show (u.q:ℤ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt u.hq))
  have hk : (i:ℝ)^2 * K ω r i ≤ (u.q:ℝ)^2*K ω r u.q := by
    rw [curvature_identity ω r hi,curvature_identity ω r u.hq]
    exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr (hp.le.trans hc)) (inv_anti₀ hp hc) _)
      (Real.rpow_le_rpow_of_nonpos u.qpos (Nat.cast_le.mpr hq)
        (by linarith [a.regular,a.tau])) (by positivity) (sq_nonneg _)
  have hd : D hw r j ≤ cap hw r n := le_ciSup
    (Set.finite_range (fun j : Fin (n+1) => D hw r j.val)).bddAbove ⟨j,Nat.lt_succ_of_le hj⟩
  rw [weight_D] at hd
  exact hk.trans ((mul_le_mul_of_nonneg_left (u.K_le_W he r) (sq_nonneg _)).trans hd)

theorem compare_cap (a : Assumptions ω τ γ r s) (w : Window ω N) (hw : Irrational ω)
    (n : ℕ) (he : w.u = CF.pair hw n) :
    w.curvature r ≤ cap hw r n ∧ cap hw r n ≤ (2*Real.pi)^2*w.curvature r := by
  have hp : w.P = CF.den hw n := congrArg CF.Pair.q he
  have hq : w.Q = CF.den hw (n+1) := congrArg CF.Pair.Q he
  constructor
  · apply w.curvature_le
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl|h₁
    · simp only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
      have hx : D hw r n ≤ cap hw r n := le_ciSup
        (Set.finite_range (fun j : Fin (n+1) => D hw r j.val)).bddAbove ⟨n,by omega⟩
      exact (Dpos hw _ _).le.trans hx
    exact old_compare a hw h₁ (by rw [← hq];exact hi.trans_lt w.strict)
  apply ciSup_le
  intro j
  have hj := den_mono hw (Nat.le_of_lt_succ j.isLt)
  rw [← hp] at hj
  rw [weight_D]
  apply (mul_le_mul_of_nonneg_left (all_W hw r j.val) (sq_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (w.le_curvature r hj) (sq_nonneg _)

end KAM.II.Fixed
