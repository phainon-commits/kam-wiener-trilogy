import KAM.I.ShellStep
import KAM.I.TwoScale

/-! A second cost controls the already constructed iterates. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton

variable {ω a b V t σ r L C τ x m : ℝ}

def price (a b V t σ : ℝ) := twoCost a * twoScale a b V t σ

theorem cost_two (hw : Irrational ω) (hm : TwoMajorant ω a b V t)
    (hb : 0 ≤ b) (ha : b ≤ a) (hv : 0 < V) (ht : 0 < t) (hs : 0 < σ) :
    SingleCost ω σ (price a b V t σ) := by
  intro ρ M f hρ _ hf hg
  have he := energy_open (hs.trans hρ) (fun r _ hr => (hf.restrict hr.le).1) hg
  have hh := hm.inverse_bound (fun _ hk => chord_pos hw hk) hb ha hv ht hs he
  exact ⟨(hh false).2,(hh true).2⟩

theorem price_sq (a b : ℝ) (hv : 0 < V) (ht : 0 < t) (hs : 0 < σ) :
    (price a b V t σ)^2 = (twoCost a)^2 * V * σ^(-a) * (1+(σ/t)^b) := by
  unfold price twoScale
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hv.le,Real.sq_sqrt (by positivity),
    ← Real.rpow_mul_natCast hs.le]
  rw [show -(a/2)*(↑(2:ℕ):ℝ) = -a by norm_num]
  ring

theorem price_growth (a : ℝ) (hb : 0 ≤ b) (hv : 0 < V)
    (ht : 0 < t) (hs : 0 < σ) (n : ℕ) :
    (price a b V t (loss σ n))^2 ≤ (price a b V t σ)^2 * ((1/2:ℝ)^(-a))^n := by
  have hp := loss_pos hs n
  have hl : loss σ n ≤ σ :=
    mul_le_of_le_one_right hs.le (pow_le_one₀ (by norm_num) (by norm_num))
  have h₁ : (loss σ n / t)^b ≤ (σ/t)^b := Real.rpow_le_rpow
    (by positivity) (div_le_div_of_nonneg_right hl ht.le) hb
  rw [price_sq a b hv ht hp, price_sq a b hv ht hs]
  refine (mul_le_mul_of_nonneg_left (add_le_add_right h₁ 1)
    (show 0 ≤ (twoCost a)^2 * V * loss σ n ^ (-a) by positivity)).trans_eq ?_
  rw [loss,Real.mul_rpow hs.le (by positivity),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),mul_comm (n:ℝ),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

theorem Restart.price_le {F u v : Strip.Seq} (h : Restart ω τ C r L x m F u v)
    (hL : 1 ≤ L) (hw : Irrational ω) (hm : TwoMajorant ω a b V t)
    (hb : 0 ≤ b) (ha : b ≤ a) (hv : 0 < V) (ht : 0 < t) :
    size (radius L) (v-u) ≤ 120 * (price a b V t (delta L))^2 *
      (err r L x m * ∑' i, Flux.envelope ((1/2:ℝ)^(-a)) i) := by
  have hl : 0 < L := by linarith
  have hs := delta_pos hl
  refine h.refined (fun i => price a b V t (loss (delta L) i)) ?_ _ _
    (by positivity) (sq_nonneg _) (price_growth a hb hv ht hs)
  intro i
  have hi := loss_pos hs i
  have hρ : 2 * loss (delta L) i < width (radius L) (delta L) i := by
    unfold width
    linarith [radius_pos hl]
  exact costs_of_single hi hρ ((width_upper hs i).trans (width_le hL))
    (mul_pos (twoCost_pos (hb.trans ha)) (twoScale_pos a b hv ht hi)).le
    (cost_two hw hm hb ha hv ht hi)

end KAM.I.Shell
