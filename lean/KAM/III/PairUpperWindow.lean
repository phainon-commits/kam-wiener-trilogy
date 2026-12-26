import KAM.III.PairLower
import KAM.II.TransferSup

noncomputable section
namespace KAM.III.SparsePairs
open KAM.I KAM.II
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)

include h in
theorem window_small {N : ℕ} (w : Window ω N) {t : ℝ} (ht : t ≤ 1)
    (hk : (N:ℝ)+1 ≤ w.P) :
    w.envelope r t (w.curvature r) ≤ max 1 (gainCost r)*rho ω r N := by
  have hh := (h.curvature_global w).trans
    (Real.rpow_le_self_of_one_le w.Pge (by norm_num))
  have hb := mul_le_mul hk hh (w.curvature_pos hw r).le w.Ppos.le
  have hbill : ((N:ℝ)+1)*w.curvature r ≤ 1*(w.P:ℝ)^2 := by
    simpa only [one_mul,pow_two] using hb
  simpa only [sub_zero,Real.sqrt_one,mul_one] using
    w.cost_limit h.data ht (by norm_num : (0:ℝ)<1) (w.curvature_pos hw r).le hbill

theorem P_base_bound {N j : ℕ} (w : Window ω N) (he : w.u = CF.pair hw (h.index j+1))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/4) (hk : (h.P j:ℝ) ≤ (N:ℝ)+1) :
    w.envelope r t (w.baseWeight r) ≤ (1+2^r+gainCost r*2^r) * envelope hw ((N:ℝ)+1) t := by
  let k := (N:ℝ)+1
  let p : ℝ := h.P j
  let q : ℝ := h.Q j
  let W := (CF.pair hw (h.index j+1)).W r
  let g := gain r p q k
  let E := envelope hw k t
  have hP : (w.P:ℝ) = p := by unfold Window.P; rw [he]; rfl
  have hQ : (w.Q:ℝ) = q := by unfold Window.Q; rw [he]; rfl
  have hp : 0 < p := Nat.cast_pos.mpr (den_pos hw _)
  have hp₁ : 1 ≤ p := Nat.one_le_cast.mpr (den_pos hw _)
  have hq : k ≤ q := by rw [← hQ]; exact w.Q_ge
  have hk₀ := first_pos N
  have hE : g*max 1 (Real.sqrt (t*k*W)) ≤ E := by
    unfold E
    rw [h.envelope_block hk₀ ht' (n := h.index j+1) hk hq]
    exact le_max_left _ _
  have hG : 0 ≤ g := by unfold g gain; positivity
  have hrho := h.envelope_rho_lower N ht ht'
  have hE₀ : 0 ≤ E := by exact (mul_nonneg hG (zero_le_one.trans (le_max_left _ _))).trans hE
  have hD : w.jumpWeight r = p^2*W := by
    unfold Window.jumpWeight
    rw [hP,hQ]
    change p^(2-r)*q^2 = p^2*(p^(-r)*q^2)
    rw [sub_eq_add_neg,Real.rpow_add hp,Real.rpow_two,mul_assoc]
  have hQ₂ : q ≤ 2*p^2 := calc
    _ ≤ 2*p^(1.72:ℝ) := (h.Q_bounds j).2
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_two] using
        Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num : (1.72:ℝ)≤2)) (by norm_num)
  have hsmall : Real.sqrt (t*k)/p ≤ 1 := by
    rw [div_le_one₀ hp]
    have hh : t*k ≤ p^2 :=
      (mul_le_mul ht' (hq.trans hQ₂) hk₀.le (by norm_num)).trans (by nlinarith [sq_nonneg p])
    simpa only [Real.sqrt_sq hp.le] using Real.sqrt_le_sqrt hh
  have hflat : g ≤ gainCost r*rho ω r N := by
    have hh := w.gain_rho h.data
    rw [sub_zero,hP,hQ] at hh
    exact hh
  have hshape : Real.sqrt (t*k*max 1 (p^2*W))/p ≤
      max (Real.sqrt (t*k)/p) (Real.sqrt (t*k*W)) := by
    have hx : 0 ≤ t*k := mul_nonneg ht hk₀.le
    rcases le_total 1 (p^2*W) with he|he
    · rw [max_eq_right he,show t*k*(p^2*W)=p^2*(t*k*W) by ring,
        Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le,mul_comm p,mul_div_cancel_right₀ _ hp.ne']
      exact le_max_right _ _
    · rw [max_eq_left he,mul_one]
      exact le_max_left _ _
  unfold Window.envelope Window.baseWeight
  rw [hD,hP,hQ]
  rw [mul_div_assoc]
  change max (rho ω r N) (g*(Real.sqrt (t*k*max 1 (p^2*W))/p)) ≤ _
  apply max_le
  · exact hrho.trans (mul_le_mul_of_nonneg_right (by
      linarith [mul_nonneg (gainCost_pos r).le (show 0 ≤ (2:ℝ)^r by positivity)]) hE₀)
  refine (mul_le_mul_of_nonneg_left (hshape.trans (max_le_max hsmall le_rfl)) hG).trans ?_
  exact hE.trans (le_mul_of_one_le_left hE₀ (by linarith [mul_nonneg (gainCost_pos r).le (show 0 ≤ (2:ℝ)^r by positivity), show 0 ≤ (2:ℝ)^r by positivity]))

end KAM.III.SparsePairs
