import KAM.II.LagRows

open scoped ComplexConjugate BigOperators
noncomputable section
namespace KAM.II
open I I.Strip I.Newton MeasureTheory

theorem wave_pullback (w : Strip.Seq) (j : ℤ) (x : ℂ) :
    wave (-j) (x-eval w x)=wave (-j) x * Complex.exp (mode j*eval w x) := by
  rw [sub_eq_add_neg,wave_translate]
  congr 1
  unfold wave
  rw [mode_neg_lag,neg_mul, mul_neg, neg_neg]

theorem wave_neg_conj_lag (j : ℤ) (x : ℝ) : wave (-j) x = conj (wave j x) := by
  simp only [wave,← Complex.exp_conj,map_mul,mode,Complex.conj_ofReal,Complex.conj_I,
    Int.cast_neg,mul_neg,neg_mul,Complex.ofReal_neg]

theorem candidate_nonzero_coeff {ρ R : ℝ} {u w v : Strip.Seq}
    (hρ : 0 < ρ) (hR : ρ ≤ R) (hu : Mem R u) (hdu : Mem R (D u))
    (hw : Mem R w) (hd : Mem R (D w)) (hsmall : size R w<ρ) (hslope : size R (D w)<1)
    (hv : Mem ρ v) (hvsmall : size ρ v<R-ρ) (hfix : compose w v=v)
    (j : ℤ) (hj : j ≠ 0) :
    mode j*candidate u v j = conv (slope u) (expSeq (mode j • w)) j := by
  rw [candidate_nonzero_integral hρ hR hu hdu hw hd hsmall hslope hv hvsmall hfix j hj]
  have hR0 := hρ.le.trans hR
  have he := (hw.scale (mode j)).1
  have hX := (he.exp_bound hR0).1
  rw [← ((mem_slope hdu).product hX hR0).1.fourier hR0 j]
  apply intervalIntegral.integral_congr
  intro x _
  have hx : |(x : ℂ).im| ≤ R := by simpa using hR0
  change eval (slope u) x * wave (-j) ((x : ℂ)-eval w x) =
    eval (conv (slope u) (expSeq (mode j • w))) x * conj (wave j x)
  rw [wave_pullback,wave_neg_conj_lag,(mem_slope hdu).eval_conv hX hx,he.eval_exp hx, eval_scale]
  ring

theorem conv_expSeries {ρ : ℝ} {a w : Strip.Seq} (hρ : 0 ≤ ρ) (ha : Mem ρ a) (hw : Mem ρ w) :
    conv a (expSeq w) = series (fun n => conv a (expTerm w n)) := by
  obtain ⟨ht,hs,_⟩ := hw.exp_majorant hρ
  have hA (n : ℕ) := ha.product (ht n) hρ
  have hS : Summable (fun n => size ρ (conv a (expTerm w n))) :=
    Summable.of_nonneg_of_le (fun _ => size_nonneg _ _) (fun n => (hA n).2) (hs.mul_left _)
  have hE := (hw.exp_bound hρ).1
  apply ((ha.product hE hρ).1).eval_ext (series_bound (fun n => (hA n).1) hS).1 hρ hρ
  intro x
  have hx : |(x : ℂ).im| ≤ ρ := by simpa using hρ
  rw [ha.eval_conv hE hx,show expSeq w=series (expTerm w) by rfl,
    eval_series ht hs hx,eval_series (fun n => (hA n).1) hS hx]
  simp_rw [fun n => ha.eval_conv (ht n) hx]
  exact tsum_mul_left.symm

theorem power_scale_lag (a : ℂ) (f : Strip.Seq) (n : ℕ) :
    power (a • f) n = a^n • power f n := by
  induction n with
  | zero => simp only [power,pow_zero,one_smul]
  | succ n ih =>
    rw [power,ih,scale_conv,conv_comm,scale_conv,conv_comm,smul_smul,pow_succ,power,mul_comm]

def lagrangeTerm (u w : Strip.Seq) (p : ℕ) (j : ℤ) : ℂ :=
  ((p+1).factorial : ℂ)⁻¹ * (mode j)^p * conv (slope u) (power w (p+1)) j

theorem candidate_lagrange_row {ρ R : ℝ} {u w v : Strip.Seq}
    (hρ : 0 < ρ) (hR : ρ ≤ R) (hu : Mem R u) (hdu : Mem R (D u))
    (hw : Mem R w) (hd : Mem R (D w))
    (hsmall : size R w<ρ) (hslope : size R (D w)<1)
    (hv : Mem ρ v) (hvsmall : size ρ v<R-ρ) (hfix : compose w v=v) (j : ℤ) :
    candidate u v j - u j = ∑' p : ℕ, lagrangeTerm u w p j := by
  by_cases hj : j=0
  · subst j
    rw [candidate_mean hρ hR hu hdu hw hd hsmall hslope hv hvsmall hfix]
    rw [tsum_eq_single 0]
    · rw [lagrangeTerm,zero_add,Nat.factorial_one,Nat.cast_one,inv_one,pow_zero,mul_one,one_mul]
      change u 0+conv (slope u) w 0-u 0=conv (slope u) (conv unit w) 0
      rw [unit,unit_conv,add_sub_cancel_left]
    · intro p hp
      simp only [lagrangeTerm,mode,Int.cast_zero,mul_zero,Complex.ofReal_zero,zero_mul,zero_pow hp,zero_mul]
  have h := candidate_nonzero_coeff hρ hR hu hdu hw hd hsmall hslope hv hvsmall hfix j hj
  let μ := mode j
  have hμ : μ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (mode_lower hj))
  have hrow (p : ℕ) : conv (slope u) (expTerm (μ • w) p) j =
      (p.factorial : ℂ)⁻¹ * μ^p * conv (slope u) (power w p) j := by
    rw [expTerm,power_scale_lag,conv_comm,scale_conv,scale_conv,conv_comm]
    exact (mul_assoc _ _ _).symm
  have h0 : conv (slope u) (expTerm (μ • w) 0) j = μ*u j := by
    rw [hrow,Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,mul_one,one_mul,power]
    change conv (slope u) unit j = _
    rw [conv_comm,unit,unit_conv]
    simp [Newton.slope,unit,spike,hj,Coeff.diagonal_apply,μ]
  have hp (p : ℕ) : conv (slope u) (expTerm (μ • w) (p+1)) j =
      μ * lagrangeTerm u w p j := by
    rw [hrow,lagrangeTerm,pow_succ]
    ring
  have hR0 := hρ.le.trans hR
  have he := (hw.scale μ).1
  obtain ⟨hE,hS,_⟩ := he.exp_majorant hR0
  have hA (p : ℕ) := (mem_slope hdu).product (hE p) hR0
  have hC : Summable (fun p => size R (conv (slope u) (expTerm (μ • w) p))) :=
    Summable.of_nonneg_of_le (fun _ => size_nonneg _ _) (fun p => (hA p).2) (hS.mul_left _)
  have hCs := (series_columns (fun p => (hA p).1) hC j).of_norm
  rw [conv_expSeries hR0 (mem_slope hdu) he,series,hCs.tsum_eq_zero_add,h0] at h
  simp only [hp,tsum_mul_left] at h
  apply mul_left_cancel₀ hμ
  rw [mul_sub]
  change mode j * candidate u v j - μ*u j = μ*∑' p, lagrangeTerm u w p j
  rw [h,add_sub_cancel_left]

end KAM.II
