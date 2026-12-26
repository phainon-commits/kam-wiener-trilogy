import KAM.II.FixedStar
import KAM.II.EnvelopeScale
import KAM.II.WindowGain

/-! The active denominator and the entire future tail account for the
linear budget, including at closed endpoints. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω τ γ r s A : ℝ} {N i j n : ℕ}

namespace Fixed
variable (hw : Irrational ω)


theorem gain_self (u : CF.Pair ω) (A : ℝ) : gain A u.q u.Q u.q = u.W A := by
  rw [gain_bill u.qpos,div_self u.qpos.ne',one_pow,mul_one,mul_comm]
  rfl

theorem tail_early (u : CF.Pair ω) (hA : 0 ≤ A) {x : ℝ} (hx : 0 < x) :
    CF.tailTerm A x u ≤ gain A u.q u.Q x := by
  rw [gain_scale hx u.qpos,gain_self,CF.tailTerm,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (le_min zero_le_one (div_pos u.qpos hx).le)
      (min_le_right _ _) (by linarith)) (u.W_pos A).le

theorem tail_late (u : CF.Pair ω) (hA : 0 ≤ A) {x : ℝ} (hx : 0 < x) :
    CF.tailTerm A x u ≤ u.W A := by
  unfold CF.tailTerm
  apply mul_le_of_le_one_right (u.W_pos A).le
  exact Real.rpow_le_one (le_min zero_le_one (div_pos u.qpos hx).le)
    (min_le_left _ _) (by linarith)

theorem gain_pairs (h : i ≤ n) (A : ℝ) {x : ℝ} (hx : 0 < x) :
    gain A (P hw i) (Q hw i) x ≤ gain A (P hw n) (Q hw n) x := by
  unfold gain
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (Ppos hw i).le (Qpos hw i).le)
    (mul_le_mul (P_mono hw h) (P_mono hw (Nat.succ_le_succ h))
      (Qpos hw i).le (Ppos hw n).le) 2) (by positivity)

theorem block_upper (a : Assumptions ω τ γ r s) (n N : ℕ) :
    rho ω (r-s) N ≤ 2^(r-s) * max (gain (r-s) (P hw n) (Q hw n) ((N:ℝ)+1))
      (star hw (r-s) n) := by
  have hA : 0 ≤ r-s := by linarith [a.weight]
  have hm : 0 < max (gain (r-s) (P hw n) (Q hw n) ((N:ℝ)+1))
      (star hw (r-s) n) := (star_pos hw a.bdd n).trans_le (le_max_right _ _)
  unfold rho phi
  apply ciSup_le
  intro k
  split
  next hk =>
    obtain ⟨i,hi⟩ := CF.tail_upper hw hA (first_pos N) hk
    apply hi.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_or_gt i.val n with h|h
    · exact le_max_of_le_left ((tail_early _ hA (first_pos N)).trans
        (gain_pairs hw h _ (first_pos N)))
    exact le_max_of_le_right ((tail_late _ hA (first_pos N)).trans (le_star hw a.bdd h))
  · exact (mul_pos (by positivity) hm).le

theorem block_future (a : Assumptions ω τ γ r s) (hQ : (N:ℝ)+1 ≤ Q hw n) :
    star hw (r-s) n ≤ (2*Real.pi)^2 * rho ω (r-s) N := by
  apply star_le
  intro j hj
  exact ((CF.pair hw j).W_le_K (strict hw (Nat.zero_lt_of_lt hj)) _).trans
    (mul_le_mul_of_nonneg_left (le_phi a.bdd (hQ.trans (P_mono hw hj))) (sq_nonneg _))

def blockCost (A : ℝ) := max (gainCost A) ((2*Real.pi)^2)

theorem blockCost_pos (A : ℝ) : 0 < blockCost A :=
  (gainCost_pos A).trans_le (le_max_left _ _)

theorem block_lower (a : Assumptions ω τ γ r s) (w : Window ω N)
    (he : w.u = CF.pair hw n) :
    max (gain (r-s) w.P w.Q ((N:ℝ)+1)) (star hw (r-s) n) ≤
      blockCost (r-s) * rho ω (r-s) N := by
  have hq : (w.Q:ℝ) = Q hw n := by unfold Window.Q; rw [he]; rfl
  exact max_le ((w.gain_rho a).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (a.rho_pos N).le))
    ((block_future hw a (w.Q_ge.trans_eq hq)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (a.rho_pos N).le))

end Fixed
end KAM.II
