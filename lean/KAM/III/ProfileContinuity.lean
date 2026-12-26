import KAM.III.ProfileBudget
import KAM.III.ProfileWeights

/-! Continuity at the zero budget and first-order control of admissible phases. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory Set

theorem Phase.val_bound (p : Phase) (x : ℝ) : |p.val x| ≤ p.cost := by
  refine (Complex.abs_re_le_norm _).trans ((p.stripMem.eval_bound (z:=x) (by simp)).trans ?_)
  have h (j : ℤ) : KAM.I.Strip.mass 0 p.seq j ≤ KAM.I.Wiener.weight s j*‖p.seq j‖ := by
    simpa [KAM.I.Strip.mass,KAM.I.Strip.weight] using
      le_mul_of_one_le_left (norm_nonneg (p.seq j))
        (KAM.I.Wiener.weight_ge_one (by norm_num [s,r]) j)
  exact p.stripMem.summable.tsum_le_tsum h p.weighted

theorem phase_bound {p : Phase} (h : p.cost ≤ 1) (x : ℝ) :
    ‖phaseExp p x-1‖ ≤ 2*p.cost := by
  have hh : ‖(p.val x:ℂ)*Complex.I‖ = |p.val x| := by
    simp [Complex.norm_real,Real.norm_eq_abs]
  unfold phaseExp
  exact (Complex.norm_exp_sub_one_le (hh ▸ (p.val_bound x).trans h)).trans
    (by rw [hh]; exact mul_le_mul_of_nonneg_left (p.val_bound x) (by norm_num))

theorem coeff_perturb {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (D : ℝ)
    (hd : ∀ x, ‖f x-g x‖ ≤ D) (j : ℤ) :
    ‖unitCoeff f j-unitCoeff g j‖ ≤ D := by
  unfold unitCoeff
  rw [← intervalIntegral.integral_sub (f:=fun x => f x*wave (-j) x) (g:=fun x => g x*wave (-j) x)
    ((hf.mul (wave_continuous (-j))).intervalIntegrable _ _)
    ((hg.mul (wave_continuous (-j))).intervalIntegrable _ _)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=fun x => f x*wave (-j) x-g x*wave (-j) x) (C:=D)
    (fun x _ => by rw [← sub_mul,norm_mul,wave_real,mul_one]; exact hd x)
  simpa using h

theorem B_small (b : ℤ) (p : Phase) (hz : p.cost ≤ 1) : B b p ≤ w b + 2*mass*p.cost := by
  have hC : Continuous (phaseExp p) := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp p.continuous).mul continuous_const)
  have hn (j : ℤ) : ‖unitCoeff (phaseExp p) (j-b)‖ ≤
      ‖unitCoeff (phaseExp Phase.zero) (j-b)‖+2*p.cost := by
    have h := coeff_perturb hC continuous_const (2*p.cost) (phase_bound hz) (j-b)
    have he : phaseExp Phase.zero = fun _ => 1 := funext fun x => by simp [phaseExp,Phase.zero_val]
    rw [he]
    calc
      _ = ‖(unitCoeff (phaseExp p) (j-b)-unitCoeff (fun _ => 1) (j-b))+
          unitCoeff (fun _ => 1) (j-b)‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hterm (j : ℤ) : w j*‖unitCoeff (phaseExp p) (j-b)‖ ≤
      w j*‖unitCoeff (phaseExp Phase.zero) (j-b)‖+w j*(2*p.cost) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hn j) (weight_nonneg _)
  have hs (q : Phase) : Summable (fun j => w j*‖unitCoeff (phaseExp q) (j-b)‖) := by
    have hd (j : ℤ) : w j*‖unitCoeff (phaseExp q) (j-b)‖ ≤ w j := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (coeff_bound (f:=phaseExp q) (fun x => (phaseExp_norm q x).le) (j-b)) (weight_nonneg j)
    exact weight_summable.of_nonneg_of_le (fun j => mul_nonneg (weight_nonneg j) (norm_nonneg _)) hd
  have ht := (hs p).tsum_le_tsum hterm ((hs Phase.zero).add (weight_summable.mul_right (2*p.cost)))
  rw [Summable.tsum_add (hs Phase.zero) (weight_summable.mul_right (2*p.cost)),tsum_mul_right] at ht
  change B b p ≤ B b Phase.zero+mass*(2*p.cost) at ht
  rw [B_zero] at ht
  linarith

theorem C_zero_bound {T : ℝ} (hT : 0 < T) (hT' : T ≤ 2*Real.pi) :
    C T ≤ W + (mass/Real.pi)*T := by
  rw [C,if_neg hT.ne']
  apply csSup_le (range_nonempty _)
  rintro _ ⟨⟨b,p⟩,rfl⟩
  by_cases hz : 2*Real.pi*p.cost/T ≤ 1
  · have hcost : p.cost ≤ T/(2*Real.pi) := by
      apply (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).2
      have hh := (div_le_one₀ hT).1 hz
      linarith
    have hz' : p.cost ≤ 1 := hcost.trans ((div_le_one₀ (by positivity)).2 hT')
    calc
      _ ≤ B b p := by
        unfold objective
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (penalty_le_one hT p.cost_nonneg) (B_nonneg _ _)
      _ ≤ w b + 2*mass*p.cost := B_small b p hz'
      _ ≤ W + (mass/Real.pi)*T := by
        have h := mul_le_mul_of_nonneg_left hcost (show 0 ≤ 2*mass by positivity [mass_nonneg])
        refine add_le_add (w_peak b) (h.trans_eq ?_)
        field_simp [Real.pi_ne_zero]
  · have hn : penalty T p.cost = 0 := max_eq_right (by linarith [lt_of_not_ge hz])
    change objective T b p ≤ W + (mass/Real.pi)*T
    rw [objective, hn, zero_mul]
    exact add_nonneg (weight_nonneg _) (mul_nonneg (div_nonneg mass_nonneg Real.pi_pos.le) hT.le)

end KAM.III.Profile
