import KAM.I.JacobiWaveShell
import KAM.I.JacobiWavePath
import KAM.I.WaveSpec

/-! Quantitative integration of the normalized inverse on the actual shell. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton

variable {ω τ γ C r p ν : ℝ} {f : Strip.Seq} {n : ℕ} {z : ℂ}

theorem band_l1 (d : Data r f) (hr : 0 ≤ r) (n : ℕ) (z : ℂ) (t : Finset ℤ) :
    (level n)^r * ∑ i ∈ t, ‖(z • band n f) i‖ ≤ (2:ℝ)^r * ‖z‖ * charge r n f := by
  have hb := d.band_bound n
  have hm : Summable (fun i => Wiener.weight r i * ‖band n f i‖) := d.band_mem n
  have he := hm.sum_le_tsum t (fun i _ => mul_nonneg (Wiener.weight_pos _ i).le (norm_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)^r * ‖z‖))
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : band n f i = 0
  · simp [hi]
  have h₁ : level n ≤ 2 * max 1 |(i:ℝ)| := by
    linarith [(hb.2.2 i hi).1,le_max_right (1:ℝ) |(i:ℝ)|]
  have h₂ := Real.rpow_le_rpow (level_pos n).le h₁ hr
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h₂
  rw [Pi.smul_apply,smul_eq_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_right h₂
    (by positivity : 0 ≤ ‖z‖ * ‖band n f i‖)).trans_eq (by unfold Wiener.weight; ring)

def packet (ω τ C r p : ℝ) : Prop :=
  WaveEstimate ω (r-p) (1/16) (K τ C r) (Real.exp (4*Real.pi)) p

theorem force_scale (c : ℂ) (hf : Force f) : Force (c • f) :=
  ⟨fun r => ((hf.1 r).scale c).1, by simp [hf.2]⟩

theorem Regime.phi_estimate (h : Regime ω τ γ C r) (hw : Irrational ω)
    (hk : BddAbove (Set.range (Strip.K ω (r-p)))) (hwave : packet ω τ C r p) :
    ∃ B : ℝ, 0 < B ∧ ∀ f, Data r f → ∀ n z, Allowed τ C r n z →
      ∀ ν : ℝ, 1 ≤ ν → ν ≤ level n → ‖z‖*ν ≤ 1 →
        Wiener.size (Wiener.weight p) (incrementAt ω τ C r n f z 1) ≤
          B * ‖z‖ * charge r n f * phi ω (r-p) ν := by
  obtain ⟨W,hW,h₁⟩ := hwave
  refine ⟨W*2^r,by positivity,?_⟩
  intro f d n z hz ν hν hν' hx
  let u := Shell.last ω τ C r n f z
  let G := z • band n f
  let F := z • cut n f
  have hF := force_scale z (d.cut_force n)
  have hG := force_scale z (d.band_bound n).1
  have ho := h.theta d hz
  have hl := level_pos n
  have hr := radius_pos hl
  have hsol (θ : ℂ) (ht : θ ∈ Metric.ball (0:ℂ) 2) :
      Solution ω (radius (level n)) (F + θ • G) (u θ) := by
    dsimp [F,G]
    rw [smul_smul,mul_comm θ z]
    exact (h.last d hz (by simpa using (Metric.mem_ball.mp ht).le : ‖θ‖ ≤ 2)).1.solution
  have he : incrementAt ω τ C r n f z 1 = u 1 - u 0 := by
    dsimp only [u,incrementAt]
    rw [h.last_zero d hz]
  rw [he]
  apply (path_estimate ho ?_).2
  intro θ ht
  have hc : θ ∈ Metric.ball (0:ℂ) 2 := Metric.closedBall_subset_ball (by norm_num) ht
  have hs : ‖θ‖ ≤ 2 := by simpa using (Metric.mem_ball.mp hc).le
  have ha := hsol θ hc
  obtain ⟨b,hb,hsb,hi,hn,hbs⟩ := slope_reciprocal_small ω hr.le ha.deriv ha.small
  have hh : tangent u θ = JacobiResponse ω (u θ) b (compose G (u θ)) :=
    funext fun i => (ho.affine_derivative Metric.isOpen_ball hr hc hF hG hsol hw hb hi hn i).deriv
  rw [hh]
  have hp (k : ℤ) (hk : G k ≠ 0) : level n/2 ≤ |(k:ℝ)| ∧ |(k:ℝ)| ≤ level n ∧
      ∀ w : ℂ, |w.im| < radius (level n) → ‖wave k (eval (u θ) w)‖ ≤ Real.exp (4*Real.pi) := by
    have hm : band n f k ≠ 0 := fun h₀ => hk (by simp [G,h₀])
    obtain ⟨h₁,h₂⟩ := (d.band_bound n).2.2 k hm
    exact ⟨h₁,h₂,h.wave_bound d hz hs h₂⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (level n)
  let t := Finset.Icc (-(N:ℤ)) (N:ℤ)
  have hmem (k : ℤ) (hk : G k ≠ 0) : k ∈ t := by
    have hx : |k| ≤ (N:ℤ) := by exact_mod_cast ((hp k hk).2.1.trans hN.le)
    exact Finset.mem_Icc.mpr (abs_le.mp hx)
  obtain ⟨h₂,h₃⟩ := h₁ ν (level n) hν hν' (u θ) b G ha.mem ha.deriv ha.small
    (h.wave_slope d hz hs (zero_lt_one.trans_le hν) hx) hb hsb hn hbs hp t hmem
  refine ⟨h₂,h₃.trans ?_⟩
  rw [show p+(r-p) = r by ring]
  have h₄ := mul_le_mul_of_nonneg_left
    (band_l1 d (by linarith [h.smooth,h.tau]) n z t)
    (mul_nonneg hW.le (phi_pos hw hk ν).le)
  dsimp only [G]
  linarith

end KAM.I.Shell
