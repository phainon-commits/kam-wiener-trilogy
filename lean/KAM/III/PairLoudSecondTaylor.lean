import KAM.III.PairLoudFixedBudget

noncomputable section
namespace KAM.III.History.Loud
open Set

theorem fderiv_real_direction (f : ℝ → ℝ) (x v : ℝ) :
    fderiv ℝ f x v=v*deriv f x := by
  calc
    _ = fderiv ℝ f x (v • (1:ℝ)) := by rw [smul_eq_mul,mul_one]
    _ = _ := by rw [map_smul,fderiv_apply_one_eq_deriv,smul_eq_mul]

theorem IteratedBudget.second_order_term {f : ℝ → ℝ} {n : ℕ} {B σ : ℝ}
    (hf : IteratedBudget (n+3) B f) (hσ : |σ| ≤ 1) :
    IteratedBudget n (2*binomBudget n*shiftCost n 1*B*|σ|^3)
      (fun x => f (x+σ)+f (x-σ)-2*f x-σ^2*deriv (deriv f) x) := by
  let g := deriv f
  have hg : IteratedBudget (n+2) B g := by
    simpa only [norm_one,mul_one,fderiv_apply_one_eq_deriv] using hf.direction (1:ℝ)
  have hgc : ContDiff ℝ n g := hg.1.of_le (by norm_cast; omega)
  have hgc' : ContDiff ℝ n (deriv g) := by
    have h' := hg.direction (1:ℝ)
    apply (show ContDiff ℝ (n+1:ℕ) (deriv g) by
      simpa only [fderiv_apply_one_eq_deriv] using h'.1).of_le
    exact_mod_cast Nat.le_succ n
  let R (t x : ℝ) := g (x+t*σ)-g (x-t*σ)-2*t*σ*deriv g x
  let H (t x : ℝ) := σ*R t x
  have hAll : ContDiff ℝ n (fun z : ℝ×ℝ => H z.1 z.2) := by
    unfold H R
    have hT : ContDiff ℝ n (fun z : ℝ×ℝ => z.1*σ) := contDiff_fst.mul contDiff_const
    have hR : ContDiff ℝ n (fun z : ℝ×ℝ => g (z.2+z.1*σ)-g (z.2-z.1*σ)-2*z.1*σ*deriv g z.2) :=
      ((hgc.comp (contDiff_snd.add hT)).sub (hgc.comp (contDiff_snd.sub hT))).sub
        (((contDiff_const.mul contDiff_fst).mul contDiff_const).mul (hgc'.comp contDiff_snd))
    exact contDiff_const.mul hR
  have hS (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      IteratedBudget n (2*binomBudget n*shiftCost n 1*B*|σ|^3) (H t) := by
    have hσ' : |t*σ| ≤ |σ| := by
      rw [abs_mul,abs_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    have h := (hg.centered_first (v:=t*σ)
      (by simpa only [Real.norm_eq_abs] using hσ'.trans hσ)).const_smul σ
    have he : H t=fun x => σ • (g (x+t*σ)-g (x-t*σ)-2 • fderiv ℝ g x (t*σ)) := by
      funext x
      rw [fderiv_real_direction]
      simp only [H,R,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
      ring
    rw [he]
    apply h.mono
    rw [Real.norm_eq_abs]
    have h' := pow_le_pow_left₀ (abs_nonneg _) hσ' 2
    calc
      _ ≤ |σ| *(2*binomBudget n*shiftCost n 1*B*|σ|^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h' (by positivity [binomBudget_nonneg n,shiftCost_nonneg n zero_le_one,hg.nonneg]))
        (abs_nonneg _)
      _ = _ := by ring
  have hI := interval_budget n (f:=H) (fun t => hAll.comp (contDiff_const.prodMk contDiff_id))
    (fun j hj x => slice_iterated_continuous hAll hj x)
    (fun t ht j hj x => (hS t ht).2 j hj x)
  have he (x : ℝ) : f (x+σ)+f (x-σ)-2*f x-σ^2*deriv g x = ∫ t in (0:ℝ)..1, H t x := by
    let A (t : ℝ) := f (x+t*σ)+f (x-t*σ)-t^2*σ^2*deriv g x
    have hA (t : ℝ) : HasDerivAt A (H t x) t := by
      have hF := hf.1.differentiable (by norm_cast)
      have ha := ((hF (x+t*σ)).hasDerivAt.comp t ((hasDerivAt_id t).mul_const σ |>.const_add x))
      have hb := ((hF (x-t*σ)).hasDerivAt.comp t ((hasDerivAt_id t).mul_const σ |>.const_sub x))
      have hC := ((((hasDerivAt_id t).pow 2).mul_const (σ^2)).mul_const (deriv g x))
      convert (ha.add hb).sub hC using 1
      all_goals first | rfl | (simp [H,R,g]; ring)
    have hCont : Continuous (fun t => H t x) :=
      hAll.continuous.comp (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hA t) (hCont.intervalIntegrable _ _)]
    unfold A
    norm_num
    ring
  rwa [funext he]

end KAM.III.History.Loud
