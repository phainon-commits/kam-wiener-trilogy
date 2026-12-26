import KAM.I.GridBoxReal

/-! Integration of the actual Jacobi derivative in the second variable. -/
noncomputable section
namespace KAM.I.Shell.Box
open Newton Strip
open Wiener (X L1)
variable {ω τ γ C r q ν A s : ℝ} {a b : X} (h : Box ω τ γ C r q ν A a b)

include h in
theorem band_norm (z : ℂ) (t : Finset ℤ) :
    q^r * ∑ i ∈ t, ‖(z • Jet.unpack r b) i‖ ≤ (2:ℝ)^r * ‖z‖ := by
  have hr : 0 ≤ r := by linarith [h.reg.smooth,h.reg.tau]
  have hm : Summable (fun i => Wiener.weight r i * ‖Jet.unpack r b i‖) :=
    Wiener.mem_coeff (Wiener.weight_pos r) b
  have he := hm.sum_le_tsum t (fun i _ => mul_nonneg (Wiener.weight_pos _ i).le (norm_nonneg _))
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity : 0 ≤ (2:ℝ)^r * ‖z‖)
    (he.trans h.band.2.1))
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : Jet.unpack r b i = 0
  · simp [hi]
  have h₁ : q ≤ 2 * max 1 |(i:ℝ)| := by
    linarith [(h.band.2.2 i hi).1,le_max_right (1:ℝ) |(i:ℝ)|]
  have h₂ := Real.rpow_le_rpow h.qpos.le h₁ hr
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h₂
  rw [Pi.smul_apply,smul_eq_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_right h₂
    (by positivity : 0 ≤ ‖z‖ * ‖Jet.unpack r b i‖)).trans_eq (by unfold Wiener.weight; ring)

theorem wave {z w : ℂ} (hz : ‖z‖ ≤ 2) (hw : ‖w‖ ≤ 4) {p : ℤ} (hp : |(p:ℝ)| ≤ q)
    (x : ℂ) (hx : |x.im| < radius q) :
    ‖Strip.wave p (eval (h.liftSeq z w) x)‖ ≤ Real.exp (4*Real.pi) := by
  have hh := h.ready hz hw
  have hi := (Complex.abs_im_le_norm _).trans ((hh.sol.mem.eval_bound hx.le).trans hh.sup)
  have hq := h.qpos
  apply (wave_norm hi p).trans
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*Real.pi*(2/q))).trans_eq ?_
  field_simp
  ring

theorem integrate (hw : Irrational ω)
    (hk : BddAbove (Set.range (Strip.K ω (r-s)))) (hwave : packet ω τ C r s) :
    ∃ B : ℝ, 0 < B ∧ ∀ {q ν A : ℝ} {a b : X} (h : Box ω τ γ C r q ν A a b),
      ∀ z w : ℂ, ‖z‖ ≤ 2 → ‖w‖ ≤ 2 →
        Wiener.size (Wiener.weight s) (h.liftSeq z w - h.liftSeq z 0) ≤
          B * ‖shift A ν w‖ * phi ω (r-s) ν := by
  obtain ⟨W,hW,h₁⟩ := hwave
  refine ⟨W*2^r,by positivity,?_⟩
  intro q ν A a b h z w hz hw'
  let u := fun θ : ℂ => h.liftSeq z (θ*w)
  let G := shift A ν w • Jet.unpack r b
  let F := h.baseForce z
  have hF := h.base_force z
  have hG := force_scale (shift A ν w) h.band.1
  have hbound (θ : ℂ) (ht : θ ∈ Metric.ball (0:ℂ) 2) : ‖θ*w‖ ≤ 4 := by
    have hj : ‖θ‖ ≤ 2 := by simpa using (Metric.mem_ball.mp ht).le
    rw [norm_mul]
    exact (mul_le_mul hj hw' (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have ho : Hol (Metric.ball (0:ℂ) 2) u := h.hol Metric.isOpen_ball (differentiableOn_const z)
    (differentiableOn_id.mul_const w) (fun _ _ => hz) hbound
  have hl := h.qpos
  have hr := radius_pos hl
  have hsol (θ : ℂ) (ht : θ ∈ Metric.ball (0:ℂ) 2) :
      Solution ω (radius q) (F + θ • G) (u θ) := by
    dsimp [F,G]
    rw [smul_smul,shift,mul_left_comm]
    exact (h.ready hz (hbound θ ht)).sol
  have he : h.liftSeq z w - h.liftSeq z 0 = u 1 - u 0 := by simp [u]
  rw [he]
  apply (path_estimate ho ?_).2
  intro θ ht
  have hc : θ ∈ Metric.ball (0:ℂ) 2 := Metric.closedBall_subset_ball (by norm_num) ht
  have ha := hsol θ hc
  obtain ⟨d,hd,hsd,hi,hn,hds⟩ := slope_reciprocal_small ω hr.le ha.deriv ha.small
  have hh : tangent u θ = JacobiResponse ω (u θ) d (compose G (u θ)) :=
    funext fun i => (ho.affine_derivative Metric.isOpen_ball hr hc hF hG hsol hw hd hi hn i).deriv
  rw [hh]
  have hp (k : ℤ) (hk : G k ≠ 0) : q/2 ≤ |(k:ℝ)| ∧ |(k:ℝ)| ≤ q ∧
      ∀ x : ℂ, |x.im| < radius q → ‖Strip.wave k (eval (u θ) x)‖ ≤ Real.exp (4*Real.pi) := by
    have hm : Jet.unpack r b k ≠ 0 := fun h₀ => hk (by simp [G,h₀])
    obtain ⟨h₁,h₂⟩ := h.band.2.2 k hm
    exact ⟨h₁,h₂,h.wave hz (hbound θ hc) h₂⟩
  obtain ⟨N,hN⟩ := exists_nat_gt q
  let t := Finset.Icc (-(N:ℤ)) (N:ℤ)
  have hmem (k : ℤ) (hk : G k ≠ 0) : k ∈ t := by
    have hx : |k| ≤ (N:ℤ) := by exact_mod_cast ((hp k hk).2.1.trans hN.le)
    exact Finset.mem_Icc.mpr (abs_le.mp hx)
  obtain ⟨h₂,h₃⟩ := h₁ ν q h.low h.high (u θ) d G ha.mem ha.deriv ha.small
    (h.ready hz (hbound θ hc)).slope hd hsd hn hds hp t hmem
  refine ⟨h₂,h₃.trans ?_⟩
  rw [show s+(r-s) = r by ring]
  have h₄ := mul_le_mul_of_nonneg_left (h.band_norm (shift A ν w) t)
    (mul_nonneg hW.le (phi_pos hw hk ν).le)
  dsimp only [G]
  linarith

end KAM.I.Shell.Box
