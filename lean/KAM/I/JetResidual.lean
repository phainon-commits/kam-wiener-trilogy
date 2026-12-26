import KAM.I.JetRealize
import KAM.I.JetCompose

/-! The recurrence at nonzero output frequencies suffices. The scalar
defect disappears after expressing the force in physical coordinates. -/
noncomputable section
namespace KAM.I.Jet
open Strip

def divisor (ω : ℝ) (i : ℤ) := wave i ω + wave i (-ω) - 2

theorem delta_coeff (ω : ℝ) (u : Seq) (i : ℤ) : delta ω u i = divisor ω i * u i := by
  simp only [delta,divisor,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,translate,Complex.ofReal_neg]
  ring

structure Recurrence (ω : ℝ) (s : Finset ℤ) (f : Seq) (n : ℕ) (a : Coeffs) : Prop where
  zero : a 0 = 0
  step : ∀ j, j < n → ∀ i, i ≠ 0 →
    divisor ω i * a (j+1) i = composition s f a n j i

variable {ω : ℝ} {s : Finset ℤ} {f u v : Seq} {n : ℕ} {a : Coeffs} {z : ℝ}

theorem Recurrence.equation (h : Recurrence ω s f n a) (z : ℝ) :
    ∃ c : ℂ, delta ω (horner (n+1) a z) =
      (z:ℂ) • horner n (composition s f a n) z + spike 0 c := by
  refine ⟨delta ω (horner (n+1) a z) 0 - (z:ℂ)*horner n (composition s f a n) z 0,?_⟩
  funext i
  by_cases hi : i = 0
  · subst i
    simp [spike]
  rw [delta_coeff,horner_succ_zero h.zero,horner_sum,horner_sum]
  simp only [Pi.add_apply,spike,if_neg hi,add_zero,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,mul_left_comm (divisor ω i) (z:ℂ)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_left_comm,shift,h.step j (Finset.mem_range.mp hj) i hi]

theorem transport (hu : Mem 2 u)
    (hv : Mem 1 v) (hv' : size 1 v ≤ 1) (hr : RealSeq u) (hr' : RealSeq v)
    (hiv : Function.RightInverse (lift v) (lift u)) (hf : Supported s f)
    {G : Seq} (hG : Mem 2 G) {c d : ℂ}
    (h : delta ω u = (z:ℂ) • (compose f u - d • G) + spike 0 c) :
    compose (delta ω u) v - (z:ℂ) • f =
      (-(z:ℂ)*d) • compose G v + spike 0 c := by
  have hd : Mem (1+size 1 v) (delta ω u) :=
    ((delta_mem ω hu).restrict (by linarith)).1
  have hF := (compose_bound hv zero_le_one hd).1
  have hG' := (hG.restrict (show 1+size 1 v ≤ 2 by linarith)).1
  have hM := (compose_bound hv zero_le_one hG').1
  have hfu := (compose_bound hu (by norm_num) (hf.mem _)).1
  have he := ((hfu.sub (hG.scale d).1).1.scale z).1
  apply (hF.sub ((hf.mem 1).scale z).1).1.eval_ext
    (((hM.scale (-(z:ℂ)*d)).1.add (mem_spike 1 0 c)).1) zero_le_one zero_le_one
  intro x
  have hx : |(x:ℂ).im| ≤ 1 := by simp
  have hy : |((lift v x):ℂ).im| ≤ 2 := by simp
  have hvx : (x:ℂ)+eval v x = lift v x := by
    rw [lift,Complex.ofReal_add,value,hr'.eval_real]
  have hux : ((lift v x):ℂ)+eval u (lift v x) = x := by
    have H := congrArg Complex.ofReal (hiv x)
    rw [lift,Complex.ofReal_add,value,hr.eval_real] at H
    exact H
  rw [eval_sub hF ((hf.mem 1).scale z).1 zero_le_one,eval_compose hv hd hx,
    eval_add (hM.scale _).1 (mem_spike _ _ _) zero_le_one,eval_scale,eval_scale,
    eval_compose hv hG' hx,hvx,h,eval_add he (mem_spike _ _ _) (by norm_num),
    eval_scale,eval_sub hfu (hG.scale _).1 (by norm_num),eval_scale,
    eval_compose hu (hf.mem _) hy,hux,eval_spike,eval_spike,wave_zero_mode,wave_zero_mode]
  ring

theorem defect_bound {F R : Seq} (hz : F 0 = 0) (hr : Mem 1 R) {c d : ℂ}
    (he : F = d • R + spike 0 c) : Mem 1 F ∧ size 1 F ≤ ‖d‖ * size 1 R := by
  apply hr.bound
  intro k
  by_cases hk : k = 0
  · subst k
    rw [mass,hz,norm_zero,mul_zero]
    exact mul_nonneg (norm_nonneg _) (mass_nonneg _ _ _)
  · rw [he]
    simp only [mass,Pi.add_apply,Pi.smul_apply,spike,if_neg hk,add_zero,norm_smul]
    exact le_of_eq (mul_left_comm _ _ _)

end KAM.I.Jet
