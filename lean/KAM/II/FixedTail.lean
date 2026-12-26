import KAM.II.FixedSafe

/-! If the crossing lies to the right of P, the full future tail is
covered by the old cap times the first available negative power.
No large constant is needed at this step. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω τ γ r s A : ℝ} {N i j n : ℕ}

namespace Fixed
variable (hw : Irrational ω)

variable {C B : ℝ}

theorem future_cap (a : Assumptions ω τ γ r s)
    (hx : P hw n ≤ cross hw (r-s) n) :
    star hw (r-s) n ≤ cap hw r n * P hw n ^ (s-2) := by
  have ha : 0 ≤ r-s := by linarith [a.weight]
  rw [← gain_cross hw a.bdd ha]
  refine (gain_mono (Ppos hw n) hx ha _ _).trans ?_
  change gain (r-s) (CF.pair hw n).q (CF.pair hw n).Q (CF.pair hw n).q ≤ _
  rw [gain_self,W_D]
  exact mul_le_mul_of_nonneg_right (D_le_cap hw r le_rfl)
    (Real.rpow_nonneg (Ppos hw n).le _)

theorem old_tail (a : Assumptions ω τ γ r s) (hs : s ≤ 2)
    (hx : P hw n ≤ cross hw (r-s) n) (hi : i < n) :
    star hw (r-s) i ≤ cap hw r n * Q hw i ^ (s-2) := by
  have hc := zero_le_one.trans (cap_ge hw r n)
  apply star_le
  intro j hj
  by_cases hn : j ≤ n
  · rw [W_D]
    exact mul_le_mul (D_le_cap hw r hn)
      (Real.rpow_le_rpow_of_nonpos (Qpos hw i) (P_mono hw hj) (by linarith))
      (Real.rpow_nonneg (Ppos hw j).le _) hc
  exact ((le_star hw a.bdd (lt_of_not_ge hn)).trans (future_cap hw a hx)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (Qpos hw i) (P_mono hw hi) (by linarith)) hc)

theorem old_entry (a : Assumptions ω τ γ r s) (hB : 1 ≤ B)
    (ht : cross hw (r-s) i * T hw r i ≤ B*P hw i ^ 2)
    (hC : C = D hw r i) (hs : star hw (r-s) i ≤ C * Q hw i ^ (s-2)) :
    C^((r-s)+1) * Q hw i ^ (4-s) ≤
      B^((r-s)+2) * P hw i ^ (2*(r-s)+2) := by
  let A := r-s
  let p := P hw i
  let q := Q hw i
  let X := cross hw A i
  have ha : 0 ≤ A := by unfold A; linarith [a.weight]
  have hp : 0 < p := Ppos hw i
  have hq : 0 < q := Qpos hw i
  have hb := zero_lt_one.trans_le hB
  have hc : 0 < C := hC.symm ▸ Dpos hw r i
  have hx : 0 < X := cross_pos hw a.bdd i
  have he : X*C ≤ B*p^2 :=
    (mul_le_mul_of_nonneg_left (hC.trans_le (D_le_T hw r i)) hx.le).trans ht
  have hm : X^(A+2)*star hw A i = (p*q)^2 :=
    (eq_div_iff (star_pos hw a.bdd i).ne').mp (cross_pow hw a.bdd ha i)
  have hu := mul_le_mul (Real.rpow_le_rpow (mul_pos hx hc).le he
    (show 0 ≤ A+2 by positivity)) hs (star_pos hw a.bdd i).le (by positivity)
  rw [Real.mul_rpow hx.le hc.le,Real.mul_rpow hb.le (by positivity),
    mul_right_comm (X^_),hm] at hu
  change C^(A+1) * q^(4-s) ≤ B^(A+2) * p^(2*A+2)
  apply le_of_mul_le_mul_right _ (show 0 < p^2*C*q^(s-2) by positivity)
  refine le_trans (le_of_eq ?_) (hu.trans_eq ?_)
  · have hc' : C^(A+1)*C = C^(A+2) := by
      rw [show A+2=A+1+1 by ring,Real.rpow_add hc (A+1) 1,Real.rpow_one]
    have hq' : q^(4-s)*q^(s-2) = q^2 := by
      rw [← Real.rpow_add hq,show 4-s+(s-2)=2 by ring,Real.rpow_two]
    calc
      _ = p^2*(C^(A+1)*C)*(q^(4-s)*q^(s-2)) := by ring
      _ = _ := by rw [hc',hq']; ring
  · have hp' : (p^2)^(A+2) = p^(2*A+2)*p^2 := by
      rw [← Real.rpow_two p,← Real.rpow_mul hp.le,← Real.rpow_add hp]
      ring_nf
    rw [hp']
    ring

end Fixed
end KAM.II
