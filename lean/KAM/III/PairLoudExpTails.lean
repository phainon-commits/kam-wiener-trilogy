import KAM.III.PairLoudTaylorBound

noncomputable section
namespace KAM.III.History.LoudPhase
open Set Filter MeasureTheory
open scoped Topology

/-- Integral continuation of exponential Taylor remainders at the origin. -/
def expTailMoment (m n : ℕ) (v : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, (1-t)^m*t^n*Real.exp (v*t)

theorem expTailMoment_deriv (m n : ℕ) (v : ℝ) : HasDerivAt (expTailMoment m n) (expTailMoment m (n+1) v) v := by
  let F := fun v t : ℝ => (1-t)^m*t^n*Real.exp (v*t)
  let G := fun v t : ℝ => (1-t)^m*t^(n+1)*Real.exp (v*t)
  let S := Metric.ball v 1
  have hF (u : ℝ) : Continuous (F u) := by unfold F; fun_prop
  have hG (u : ℝ) : Continuous (G u) := by unfold G; fun_prop
  have hSub : S ∈ 𝓝 v := Metric.ball_mem_nhds v zero_lt_one
  have hC : ∀ t ∈ Ioc (0:ℝ) 1, ∀ u ∈ S, ‖G u t‖ ≤ Real.exp (|v|+1) := by
    intro t ht u hu
    have hu' : |u-v| < 1 := by simpa only [S,Metric.mem_ball,Real.dist_eq] using hu
    have hu'' : |u| ≤ |v|+1 := by
      have h := abs_sub_le u v 0
      rw [sub_zero,sub_zero] at h
      linarith only [h,hu']
    have ht₀ : 0 ≤ t := ht.1.le
    have ht₁ : t ≤ 1 := ht.2
    have hl : 0 ≤ 1-t := sub_nonneg.mpr ht₁
    have hG₀ : 0 ≤ G u t := by
      unfold G
      have h := sub_nonneg.mpr ht₁
      positivity
    rw [Real.norm_eq_abs,abs_of_nonneg hG₀]
    have hPow : (1-t)^m*t^(n+1) ≤ 1 := mul_le_one₀ (pow_le_one₀ hl (by linarith only [ht₀]))
      (by positivity) (pow_le_one₀ ht₀ ht₁)
    refine (mul_le_of_le_one_left (Real.exp_nonneg _) hPow).trans (Real.exp_monotone ?_)
    have H : u*t ≤ |u| *t := mul_le_mul_of_nonneg_right (le_abs_self u) ht₀
    exact H.trans ((mul_le_of_le_one_right (abs_nonneg _) ht₁).trans hu'')
  have hder (t u : ℝ) : HasDerivAt (fun v => F v t) (G u t) u := by
    have hline : HasDerivAt (fun v : ℝ => v*t) t u := by simpa using (hasDerivAt_id u).mul_const t
    have hd := ((Real.hasDerivAt_exp (u*t)).comp u hline).const_mul ((1-t)^m*t^n)
    have hEq : (1-t)^m*t^n*(Real.exp (u*t)*t) = G u t := by unfold G; rw [pow_succ]; ring
    rw [← hEq]
    exact hd
  have H := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a:=(0:ℝ)) (b:=1) (μ:=volume) (F:=F) (F':=G) hSub
    (Eventually.of_forall fun y => (hF y).aestronglyMeasurable) ((hF v).intervalIntegrable _ _)
    (hG v).aestronglyMeasurable
    (ae_of_all _ (fun t ht => hC t (by simpa using ht)))
    ((continuous_const : Continuous (fun _ : ℝ => Real.exp (|v|+1))).intervalIntegrable _ _)
    (ae_of_all _ (fun t _ u _ => hder t u))
  exact H.2

theorem expTailMoment_smooth (m n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (expTailMoment m n) := by
  apply contDiff_infty.mpr
  intro q
  induction q generalizing n with
  | zero => exact contDiff_zero.mpr (show Differentiable ℝ (expTailMoment m n) from
      fun v => (expTailMoment_deriv m n v).differentiableAt).continuous
  | succ q ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    exact ⟨fun v => (expTailMoment_deriv m n v).differentiableAt,by simp,
      by rw [show deriv (expTailMoment m n)=expTailMoment m (n+1) from funext (fun v => (expTailMoment_deriv m n v).deriv)]
         exact ih (n+1)⟩

theorem expTailMoment_base (v : ℝ) : v*expTailMoment 0 0 v = Real.exp v-1 := by
  have hd (t : ℝ) : HasDerivAt (fun t => Real.exp (v*t)) (v*Real.exp (v*t)) t := by
    have hline : HasDerivAt (fun s : ℝ => v*s) v t := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul v
    simpa only [mul_comm (Real.exp (v*t)) v] using hline.exp
  unfold expTailMoment
  simp only [pow_zero,one_mul]
  rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) ((by fun_prop : Continuous (fun t => v*Real.exp (v*t))).intervalIntegrable _ _)]
  simp

theorem expTailMoment_succ (m : ℕ) (v : ℝ) :
    v*expTailMoment (m+1) 0 v = (m+1)*expTailMoment m 0 v-1 := by
  let G (t : ℝ) := (1-t)^(m+1)*Real.exp (v*t)
  have hD (t : ℝ) : HasDerivAt G
      (v*((1-t)^(m+1)*Real.exp (v*t))-(m+1)*((1-t)^m*Real.exp (v*t))) t := by
    have h₁ := (((hasDerivAt_id t).const_sub 1).pow (m+1))
    have h₂ := (((hasDerivAt_id t).const_mul v).exp)
    have hd := h₁.mul h₂
    change HasDerivAt G
      ((((m+1:ℕ):ℝ)*(1-t)^m * (-1))*Real.exp (v*t)+
        (1-t)^(m+1)*(Real.exp (v*t)*(v*1))) t at hd
    rw [Nat.cast_add,Nat.cast_one] at hd
    convert hd using 1 <;> first | rfl | ring
  have hC₁ : Continuous (fun t : ℝ => v*((1-t)^(m+1)*Real.exp (v*t))) := by fun_prop
  have hC₂ : Continuous (fun t : ℝ => (m+1:ℝ)*((1-t)^m*Real.exp (v*t))) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1) (fun t _ => hD t)
    ((hC₁.sub hC₂).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hC₁.intervalIntegrable _ _) (hC₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  have h₀ : G 0=1 := by simp [G]
  have h₁ : G 1=0 := by simp [G]
  rw [h₀,h₁] at h
  unfold expTailMoment
  simp only [pow_zero,mul_one]
  linarith only [h]

theorem taylor3_factor {b x : ℝ} (hb : b ≠ 0) :
    taylorRemainder3 b x= -(b^3*x^4/6)*expTailMoment 3 0 (b*x) := by
  let v := b*x
  have h := expTailMoment_base v
  have h₁ := expTailMoment_succ 0 v
  have h₂ := expTailMoment_succ 1 v
  have h₃ := expTailMoment_succ 2 v
  norm_num at h₁ h₂ h₃
  have hP : v^4*expTailMoment 3 0 v = 6*(Real.exp v-1-v-v^2/2-v^3/6) := by
    linear_combination (v^3)*h₃+3*(v^2)*h₂+6*v*h₁+6*h
  apply mul_left_cancel₀ hb
  calc
    b*taylorRemainder3 b x = 1+v+v^2/2+v^3/6-Real.exp v := by
      unfold taylorRemainder3 exponentialPrimitive v
      field_simp [hb]
      ring
    _ = -(v^4/6)*expTailMoment 3 0 v := by
      linear_combination (1/6:ℝ)*hP
    _ = b*(-(b^3*x^4/6)*expTailMoment 3 0 (b*x)) := by
      dsimp [v]
      ring

theorem exp_neg_linear_factor {b v : ℝ} (hb : b ≠ 0) :
    (1-Real.exp (-b*v))/b=v-b*v^2*expTailMoment 1 0 (-b*v) := by
  let z := -b*v
  have h0 := expTailMoment_base z
  have h1 := expTailMoment_succ 0 z
  norm_num at h1
  have H : z^2*expTailMoment 1 0 z=Real.exp z-1-z := by linear_combination z*h1+h0
  dsimp [z] at H
  apply (div_eq_iff hb).mpr
  linear_combination H

end KAM.III.History.LoudPhase
