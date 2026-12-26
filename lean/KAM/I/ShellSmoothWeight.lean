import KAM.I.ShellTheorem

/-! Higher moments of the input only enter as bounds on the already
constructed shell increments. The Newton smallness radius stays fixed. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton Filter Topology

variable {ω τ γ C r p : ℝ} {f v : Strip.Seq} {z : ℂ}

def Moments (f : Strip.Seq) := ∀ n : ℕ, Wiener.Mem (Wiener.weight (n:ℝ)) f

theorem high_charge (d : Data r f) (n : ℕ) {q : ℝ} (hq : 0 ≤ q)
    {N : ℕ} (hN : r+q ≤ (N:ℝ)) (hm : Wiener.Mem (Wiener.weight (N:ℝ)) f) :
    charge r n f * (level n)^q ≤ (2:ℝ)^q * Wiener.size (Wiener.weight (N:ℝ)) f := by
  have hb := d.band_bound n
  have he (i) : Wiener.weight r i * ‖band n f i‖ * (level n)^q ≤
      (2:ℝ)^q * (Wiener.weight (N:ℝ) i * ‖f i‖) := by
    have hpos := Wiener.weight_pos (N:ℝ) i
    by_cases hi : band n f i = 0
    · rw [hi,norm_zero,mul_zero,zero_mul]
      positivity
    obtain ⟨h₁,h₂⟩ := hb.2.2 i hi
    have h₃ : band n f i = f i := by
      have hx : ¬ |(i:ℝ)| ≤ level n / 2 := by
        intro hj
        simp [band,cut,hj,h₂] at hi
      simp [band,cut,hx,h₂]
    let W := max (1:ℝ) |(i:ℝ)|
    have hw : 1 ≤ W := le_max_left _ _
    have hp := zero_lt_one.trans_le hw
    have h₄ : level n ≤ 2*W := by linarith [show |(i:ℝ)| ≤ W from le_max_right _ _]
    have h₅ : W^r * (level n)^q ≤ (2:ℝ)^q * W^(N:ℝ) := by
      refine (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (level_pos n).le h₄ hq) (by positivity : 0 ≤ W^r)).trans ?_
      rw [Real.mul_rpow (by norm_num) hp.le,mul_left_comm,
        ← Real.rpow_add hp]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw hN) (by positivity)
    rw [h₃,mul_right_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₅ (norm_nonneg _)
  have h₁ : Summable (fun i => Wiener.weight r i * ‖band n f i‖) := d.band_mem n
  have h₂ : Summable (fun i => Wiener.weight (N:ℝ) i * ‖f i‖) := hm
  have hh := (h₁.mul_right ((level n)^q)).tsum_le_tsum he (h₂.mul_left ((2:ℝ)^q))
  rwa [tsum_mul_left,tsum_mul_right] at hh

theorem Regime.smooth_mem (h : Regime ω τ γ C r) (d : Data r f) (hz : RealParameter τ C r z)
    (hv : Converges (r-2*τ) (branch ω τ C r f z) v)
    (hs : ∀ n : ℕ, Wiener.Mem (Wiener.weight (n:ℝ)) f) (hp : 0 ≤ p) :
    Converges p (branch ω τ C r f z) v := by
  let q := p+2*τ+1
  have hq : 0 ≤ q := by unfold q; linarith [h.tau]
  obtain ⟨N,hN⟩ := exists_nat_gt (r+q)
  let B := coarse τ C r p * ‖z‖
  have hb : 0 ≤ B := by
    have h₁ := conversion_pos hp
    have h₂ := K_pos τ h.positive r
    unfold B coarse
    positivity
  let A := (2:ℝ)^q * Wiener.size (Wiener.weight (N:ℝ)) f
  let U := branch ω τ C r f z
  have hm (i) := h.norm_data d hz i
  have he (i) : Wiener.size (Wiener.weight p) (inc U i) ≤
      B * A * (1/2:ℝ)^i := by
    obtain ⟨_,_,hi,h₀⟩ := hm i
    have hj := (h.next d hz i).2.coarse_le (level_pos i) hp hi h₀
    have ht : 0 ≤ charge r i f := charge_nonneg _ _ _
    have h₁ : p+2*τ-r ≤ q-1 := by unfold q; linarith [h.smooth,h.tau]
    have h₂ := Real.rpow_le_rpow_of_exponent_le (level_ge i) h₁
    refine hj.trans ((mul_le_mul_of_nonneg_left h₂ (mul_nonneg hb ht)).trans ?_)
    rw [Real.rpow_sub (level_pos i),Real.rpow_one,div_eq_mul_inv,← mul_assoc,
      mul_assoc B (charge r i f)]
    rw [one_div,inv_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (high_charge d i hq hN.le (hs N)) hb)
      (inv_nonneg.mpr (level_pos i).le)
  have hj : Summable (fun i => B * A * (1/2:ℝ)^i) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have hsum := Summable.of_nonneg_of_le (fun i => tsum_nonneg fun k =>
    mul_nonneg (Wiener.weight_pos _ k).le (norm_nonneg _)) he hj
  obtain ⟨w,hw⟩ := limit_wiener
    (fun i => (poly_weight hp (level_pos i) (hm i).1 (hm i).2.1).1) hsum
  rwa [same_limit (by linarith [h.smooth]) hp hv hw]

end KAM.I.Shell
