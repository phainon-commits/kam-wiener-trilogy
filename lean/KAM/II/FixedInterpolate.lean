import KAM.II.FixedTail

/-! The old maximizer pays for its own successor. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω τ γ r s A : ℝ} {N i j n : ℕ}

namespace Fixed
variable (hw : Irrational ω)

variable {C B p q : ℝ}

theorem seven_eighths (hr : 9/2 < r) (hs : s < 1)
    (hp : 1 ≤ p) (hq : 0 < q) (hc : 0 < C) (hb : 1 ≤ B)
    (he : C*p^(r-2) = q^2)
    (hh : C^((r-s)+1) * q^(4-s) ≤ B^((r-s)+2) * p^(2*(r-s)+2)) :
    C ≤ B*p^((7:ℝ)/8) := by
  let d := r-s+3-s/2
  let e := (r-2)*(2-s/2)
  have hd : 0 < d := by unfold d; linarith
  have hp' := zero_lt_one.trans_le hp
  have hb' := zero_lt_one.trans_le hb
  have hq' : q^(4-s) = C^(2-s/2)*p^e := by
    unfold e
    rw [show 4-s=2*(2-s/2) by ring,Real.rpow_mul hq.le,Real.rpow_two,
      ← he,Real.mul_rpow hc.le (by positivity),← Real.rpow_mul hp'.le]
  rw [hq',← mul_assoc,← Real.rpow_add hc,show (r-s+1)+(2-s/2) = d by unfold d;ring] at hh
  rw [← Real.rpow_le_rpow_iff hc.le (by positivity) hd]
  apply le_of_mul_le_mul_right _ (show 0 < p^e by positivity)
  apply hh.trans
  rw [Real.mul_rpow hb'.le (by positivity),← Real.rpow_mul hp'.le,mul_assoc,
    ← Real.rpow_add hp']
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hb (by unfold d; linarith))
    (Real.rpow_le_rpow_of_exponent_le hp (by unfold e d; linarith only [shape hr hs]))
    (by positivity) (by positivity)

theorem interpolate_old {R : ℝ} (hr : 9/2 < r)
    (hp : 0 < p) (hR : 0 < R) (hc : 0 < C) (hb : 1 ≤ B)
    (h₁ : C ≤ B*p^((7:ℝ)/8)) (h₂ : C*p^(r-2) ≤ R^2) :
    C ≤ B*R^(improved r) := by
  let d := 2/(r-2+7/8)
  have hv : 0 < r-2+7/8 := by linarith
  have hh : d*(7/8) = improved r := by unfold d improved; ring
  rcases le_total p (R^d) with h|h
  · have he := Real.rpow_le_rpow hp.le h (by norm_num : (0:ℝ) ≤ 7/8)
    rw [← Real.rpow_mul hR.le,hh] at he
    exact h₁.trans (mul_le_mul_of_nonneg_left he (zero_le_one.trans hb))
  have he := Real.rpow_le_rpow (Real.rpow_nonneg hR.le _) h
    (show 0 ≤ r-2 by linarith)
  apply le_trans _ (le_mul_of_one_le_left (by positivity) hb)
  apply le_of_mul_le_mul_right _ (show 0 < (R^d)^(r-2) by positivity)
  apply ((mul_le_mul_of_nonneg_left he hc.le).trans h₂).trans_eq
  have hz : improved r + d*(r-2) = 2 := by
    rw [← hh,← mul_add,add_comm (7/8:ℝ)]
    exact div_mul_cancel₀ _ hv.ne'
  rw [← Real.rpow_mul hR.le,← Real.rpow_add hR, hz, Real.rpow_two]

theorem improved_cap (a : Assumptions ω τ γ r s)
    (hr : 9/2 < r) (hs : s < 1) (hB : 1 ≤ B)
    (ht : ∀ j, cross hw (r-s) j * T hw r j ≤ B*P hw j ^ 2)
    (hx : P hw n ≤ cross hw (r-s) n)
    (hi : i < n) (he : cap hw r n = D hw r i) :
    cap hw r n ≤ B*P hw n ^ (improved r) := by
  have hc := zero_lt_one.trans_le (cap_ge hw r n)
  have hy := old_tail hw a (by linarith) hx hi
  have h₁ := old_entry hw a hB (ht i) he hy
  have h₂ := (congrArg (fun x : ℝ => x * P hw i ^ (r-2)) he).trans (D_successor hw r i)
  have h₃ := seven_eighths hr hs (Pge hw i) (Qpos hw i) hc hB h₂ h₁
  exact interpolate_old hr (Ppos hw i) (Ppos hw n) hc hB h₃
    (h₂.trans_le (pow_le_pow_left₀ (Qpos hw i).le (P_mono hw hi) 2))

end Fixed
end KAM.II
